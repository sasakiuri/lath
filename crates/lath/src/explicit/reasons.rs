//! Render explicit evidence from resolved identities. The syntax tree supplies
//! grouping and argument order, never text to splice into a Lean command.

use super::{emit, malformed, node, one, quote, targets};
use crate::{mir, Error};
use serde_json::Value;
use std::vec::IntoIter;

type Result<T> = std::result::Result<T, Error>;

fn text(value: &Value) -> Result<&str> {
    value.as_str().ok_or_else(malformed)
}

fn children<'a>(r: &'a Value, id: &str) -> Result<Vec<&'a str>> {
    node(r, id)?["children"]
        .as_array()
        .ok_or_else(malformed)?
        .iter()
        .map(text)
        .collect()
}

struct Reason<'a> {
    resolution: &'a Value,
    id: &'a str,
    obligation: &'a Value,
    uses: IntoIter<&'a str>,
    expressions: IntoIter<&'a str>,
}

impl Reason<'_> {
    fn reference(&mut self, origin: &str) -> Result<String> {
        let r = self.resolution;
        let id = self.uses.next().ok_or_else(malformed)?;
        let usage = node(r, id)?;
        if usage["kind"] != "use" || usage["origin"] != origin {
            return Err(malformed());
        }
        let name = text(&usage["name"])?;
        match text(&usage["status"])? {
            "bound" => {
                let key = one(r, id, "refers")?;
                let target = node(r, key)?;
                if target["name"] != name {
                    return Err(malformed());
                }
                match text(&target["kind"])? {
                    "binder" => {
                        let active = self.obligation["context"]
                            .as_array()
                            .ok_or_else(malformed)?;
                        if !active.iter().any(|v| v == key)
                            || (target["type"] == "Proof"
                                && self.obligation["premises"].get(key).is_none())
                        {
                            return Err(malformed());
                        }
                    }
                    "declaration"
                        if matches!(
                            target["form"].as_str(),
                            Some("theorem" | "lemma" | "definition")
                        ) =>
                    {
                        let declarations = r["declarations"].as_array().ok_or_else(malformed)?;
                        if !declarations
                            .iter()
                            .any(|v| v["id"] == key && v["state"] == "pending")
                        {
                            return Err(malformed());
                        }
                    }
                    _ => return Err(malformed()),
                }
                Ok(crate::target_mir::quoted(crate::target_mir::name(target)?))
            }
            "unknown" => {
                // An unbound use is only admissible at a library position
                // explicitly selected by the resolver, including nested heads.
                let library = r["libraryUses"].as_array().ok_or_else(malformed)?;
                if !mir::is_library(name)
                    || !library.iter().any(|item| {
                        item["reason"] == self.id && item["id"] == id && item["name"] == name
                    })
                {
                    return Err(malformed());
                }
                Ok(crate::target_mir::library(name))
            }
            _ => Err(malformed()),
        }
    }

    fn operand(&mut self, syntax: &str) -> Result<String> {
        let key = self.expressions.next().ok_or_else(malformed)?;
        let row = node(self.resolution, key)?;
        let origin = text(&row["origin"])?;
        // A folded expression may originate below the enclosing term wrapper.
        if row["kind"] != "expression"
            || row["status"] != "resolved"
            || !(origin == syntax || origin.starts_with(&format!("{syntax}/")))
        {
            return Err(malformed());
        }
        Ok(format!("({})", emit::expression(self.resolution, key)?))
    }

    fn application(&mut self, syntax: &str, depth: usize) -> Result<String> {
        let r = self.resolution;
        if depth > 96 || node(r, syntax)?["kind"] != "application" {
            return Err(malformed());
        }
        let parts = children(r, syntax)?;
        let (head, args) = parts.split_first().ok_or_else(malformed)?;
        let mut term = self.reference(head)?;
        for arg in args {
            if node(r, arg)?["kind"] != "argument" {
                return Err(malformed());
            }
            let value = match children(r, arg)?.as_slice() {
                [key] => match text(&node(r, key)?["kind"])? {
                    "reference" => self.reference(key)?,
                    "NUM" => self.operand(key)?,
                    // The grammar's sole single literal argument is "_".
                    // Lean must solve it. An unresolved placeholder fails.
                    "literal" => "_".to_owned(),
                    _ => return Err(malformed()),
                },
                [_, key, _] => match text(&node(r, key)?["kind"])? {
                    "application" => format!("({})", self.application(key, depth + 1)?),
                    "term" => self.operand(key)?,
                    _ => return Err(malformed()),
                },
                _ => return Err(malformed()),
            };
            term.push(' ');
            term.push_str(&value);
        }
        Ok(term)
    }

    fn logic(&mut self, syntax: &str, rule: &str) -> Result<String> {
        let parts = children(self.resolution, syntax)?;
        match (rule, parts.as_slice()) {
            ("inclusion" | "implication" | "contradiction", [_, f, h]) => {
                Ok(format!("{} {}", self.reference(f)?, self.reference(h)?))
            }
            ("specialization", [_, f, _, t]) => {
                Ok(format!("{} {}", self.reference(f)?, self.operand(t)?))
            }
            ("conjunction", [_, h, k]) => Ok(format!(
                "_root_.And.intro {} {}",
                self.reference(h)?,
                self.reference(k)?
            )),
            (projection, [_, h]) => {
                let head = match projection {
                    "first" => "And.left",
                    "second" => "And.right",
                    "forward" => "Iff.mp",
                    "backward" => "Iff.mpr",
                    "falsity" => "False.elim",
                    _ => return Err(malformed()),
                };
                Ok(format!("_root_.{head} {}", self.reference(h)?))
            }
            _ => Err(malformed()),
        }
    }

    fn needs_search(&self) -> Error {
        let origin =
            one(self.resolution, self.id, "origin").and_then(|id| node(self.resolution, id));
        let offset = origin.ok().and_then(|n| n["span"][0].as_u64()).unwrap_or(0);
        Error::new(
            offset as usize,
            "explicit.search: this reason requires proof search",
        )
    }

    fn method(&self, phrase: &str) -> Result<String> {
        let graph = &self.resolution["mir"];
        let goal = mir::reduce(graph, &self.obligation["goal"]).map_err(|_| malformed())?;
        match (phrase, goal[0].as_str()) {
            ("reflexivity", Some("=")) if mir::alpha(&goal[2], &goal[3]) => Ok("rfl".into()),
            ("reflexivity", Some("≤")) if mir::alpha(&goal[2], &goal[3]) => {
                Ok("_root_.le_refl _".into())
            }
            ("adding one", Some("<")) => Ok("_root_.lt_add_one _".into()),
            ("nonnegativity of natural numbers", Some("≤")) => Ok("_root_.Nat.zero_le _".into()),
            ("monotonicity of the successor", Some("≤")) => {
                // Keep the named step's exact predecessor premise. No
                // recursive proof search or invented hypothesis is permitted.
                for binding in self.obligation["context"]
                    .as_array()
                    .ok_or_else(malformed)?
                {
                    let key = text(binding)?;
                    let Some(premise) = self.obligation["premises"].get(key) else {
                        continue;
                    };
                    let p = mir::reduce(graph, premise).map_err(|_| malformed())?;
                    if p[0] == "≤"
                        && p[2][1] == "ℕ"
                        && [2, 3].into_iter().all(|i| {
                            goal[i][0] == "+"
                                && goal[i][1] == "ℕ"
                                && goal[i][2] == p[i]
                                && goal[i][3] == serde_json::json!(["number", "ℕ", "1"])
                        })
                    {
                        let name = quote(text(&node(self.resolution, key)?["name"])?)?;
                        return Ok(format!("_root_.Nat.succ_le_succ {name}"));
                    }
                }
                Err(malformed())
            }
            _ => Err(self.needs_search()),
        }
    }
}

pub(super) fn render(resolution: &Value, reason_id: &str) -> Result<String> {
    let row = node(resolution, reason_id)?;
    if resolution["complete"] != true || row["kind"] != "reason" || row["status"] != "unchecked" {
        return Err(malformed());
    }
    let mut obligations = resolution["obligations"]
        .as_array()
        .ok_or_else(malformed)?
        .iter()
        .filter(|o| o["reason"] == reason_id);
    let obligation = obligations.next().ok_or_else(malformed)?;
    if obligations.next().is_some()
        || one(resolution, text(&obligation["step"])?, "reason")? != reason_id
    {
        return Err(malformed());
    }
    let mut reason = Reason {
        resolution,
        id: reason_id,
        obligation,
        uses: targets(resolution, reason_id, "uses")?.into_iter(),
        expressions: targets(resolution, reason_id, "expression")?.into_iter(),
    };
    let syntax = children(resolution, text(&row["origin"])?)?;
    let value = text(&row["value"])?;
    let term = match (text(&row["form"])?, syntax.as_slice()) {
        ("application", [application]) | ("explicit", [_, application]) => {
            reason.application(application, 0)?
        }
        ("logic", [logic]) => reason.logic(
            logic,
            value.split_whitespace().next().ok_or_else(malformed)?,
        )?,
        ("replacement", [id]) => {
            let parts = children(resolution, id)?;
            let fact = reason.reference(parts.get(2).ok_or_else(malformed)?)?;
            mir::replacement::emit(resolution, obligation, &fact).ok_or_else(malformed)?
        }
        ("scalar", [id]) => {
            let parts = children(resolution, id)?;
            let arity = reason.uses.len();
            let phrase = mir::scalar::phrase(value, arity).ok_or_else(malformed)?;
            let offset = phrase.split_whitespace().count();
            if parts.len() != offset + arity {
                return Err(malformed());
            }
            let refs = parts[offset..]
                .iter()
                .map(|part| reason.reference(part))
                .collect::<Result<Vec<_>>>()?;
            mir::scalar::emit(phrase, &refs).ok_or_else(malformed)?
        }
        ("method", [_]) => reason.method(value)?,
        ("automatic", _) => return Err(reason.needs_search()),
        _ => return Err(malformed()),
    };
    if reason.uses.next().is_some() || reason.expressions.next().is_some() {
        return Err(malformed());
    }
    Ok(term)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn resolve(input: &str) -> Value {
        mir::resolve(input, "Public").unwrap()
    }

    fn terms(input: &str) -> Vec<String> {
        let result = resolve(input);
        assert_eq!(result["diagnostics"], json!([]), "{input}");
        result["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .map(|o| render(&result, o["reason"].as_str().unwrap()).unwrap())
            .collect()
    }

    const CHOICE: &str = "theorem source\nlet P : Prop\nassume left : P\nassume right : P\nshow P\nproof\nby Lean right\nend\n";

    #[test]
    fn retains_argument_order_and_binding() {
        assert_eq!(terms(CHOICE), ["«right»"]);
        let statements = "theorem compose\nlet P, Q, R : Prop\nassume input : P\nassume f : P → Q\nassume g : Q → R\nshow R\nproof\nby Lean g (f input)\nend\n";
        assert_eq!(terms(statements), ["«g» («f» «input»)"]);
        let logic = "theorem pair\nlet P : Prop\nassume h : P\nassume k : P\nshow P ∧ P\nproof\nby conjunction k h\nend\n";
        assert_eq!(terms(logic), ["_root_.And.intro «k» «h»"]);
        let point = "theorem point\nlet x ∈ ℕ\nlet P : ℕ → Prop\nassume f : ∀ n : ℕ, P(n)\nshow P(x + 1)\nproof\nby specialization f at x + 1\nend\n";
        assert_eq!(terms(point), ["«f» ((«x» + (1 : ℕ)))"]);
        assert_eq!(
            terms(&point.replace("specialization f at x + 1", "Lean f (x + 1)")),
            terms(point)
        );
        assert_eq!(
            terms(
                &point
                    .replace("specialization f at x + 1", "Lean f ((0 : ℕ))")
                    .replace("x + 1", "0")
            ),
            ["«f» (((0 : ℕ) : ℕ))"]
        );
        let numeric = point
            .replace("specialization f at x + 1", "Lean f 0")
            .replace("x + 1", "0");
        assert_eq!(terms(&numeric), ["«f» ((0 : ℕ))"]);
    }

    #[test]
    fn nested_legacy_applications() {
        let input = "theorem transfer\nlet x, y, z ∈ ℝ\nassume h : y = x\nassume g : y = z\nshow x = z\nproof\nby Lean Eq.trans (Eq.symm h) g\nend\n";
        assert_eq!(terms(input), ["_root_.Eq.trans (_root_.Eq.symm «h») «g»"]);
        assert_eq!(terms(input), terms(&input.replace("Lean ", "")));
        let congruence = "lemma duplicate\nlet x, y ∈ ℕ\nassume h : x = y\nshow x + x = y + y\nproof\nby congr (congrArg Add.add h) h\nend\n";
        assert_eq!(
            terms(congruence),
            ["_root_.congr (_root_.congrArg _root_.Add.add «h») «h»"]
        );
        let zero = "lemma zeroBound\nlet x ∈ ℕ\nshow 0 ≤ x\nproof\nby Nat.zero_le _\nend\n";
        assert_eq!(terms(zero), ["_root_.Nat.zero_le _"]);
    }

    #[test]
    fn checked_method_premises() {
        let induction = include_str!("../../../../examples/step_bound.lath");
        assert_eq!(
            terms(induction),
            ["_root_.Nat.zero_le _", "_root_.Nat.succ_le_succ «ih»"]
        );
        assert_eq!(
            terms(include_str!("../../../../examples/successor.lath")),
            ["_root_.lt_add_one _", "rfl"]
        );
        let step = "lemma next\nlet x, y ∈ ℕ\nassume unused : y ≤ x\nassume chosen : x ≤ y\nshow x + 1 ≤ y + 1\nproof\nby monotonicity of the successor\nend\n";
        assert_eq!(terms(step), ["_root_.Nat.succ_le_succ «chosen»"]);
        let missing = resolve(&step.replace("assume chosen : x ≤ y\n", ""));
        assert!(render(
            &missing,
            missing["obligations"][0]["reason"].as_str().unwrap()
        )
        .is_err());
    }

    #[test]
    fn rejects_open_or_damaged_reasons() {
        for form in [
            "?unfinished",
            "sorry",
            "admit",
            "automatic reasoning",
            "auto",
            "symmetry",
        ] {
            let r = resolve(&CHOICE.replace("Lean right", form));
            let id = r["obligations"][0]["reason"].as_str().unwrap();
            assert!(render(&r, id).is_err(), "{form}");
        }
        let mut r = resolve(CHOICE);
        let id = r["obligations"][0]["reason"].as_str().unwrap().to_owned();
        r["obligations"][0]["premises"] = json!({});
        assert!(render(&r, &id).is_err());
        let mut r = resolve(CHOICE);
        r["obligations"][0]["context"] = json!([]);
        assert!(render(&r, &id).is_err());
        let mut r = resolve(CHOICE);
        let nodes = r["mir"]["nodes"].as_array_mut().unwrap();
        let usage = nodes.iter_mut().find(|n| n["kind"] == "use").unwrap();
        usage["name"] = json!("right»\n#check bogus");
        assert!(render(&r, &id).is_err());
    }
}
