//! Emit structured proofs from a freshly resolved local document.
//! Keep nested proof scopes in Lean and map each line to its MIR owner.

use super::{emit::expression, malformed, node, one, quote, reasons, targets};
use crate::Error;
use serde_json::Value;
use std::collections::{HashMap, HashSet};

type Lines = Vec<(usize, String, String)>;
type Result<T> = std::result::Result<T, Error>;

#[cfg(test)]
fn render(resolution: &Value, declaration_id: &str) -> Result<Lines> {
    with_terms(resolution, declaration_id, &Default::default())
}

pub(super) fn with_terms(
    resolution: &Value,
    declaration_id: &str,
    terms: &HashMap<String, super::emit::Derived>,
) -> Result<Lines> {
    if resolution["complete"] != true || resolution["mir"]["format"] != "lath.mir" {
        return Err(Error::new(
            0,
            "explicit.block: expected a resolved document",
        ));
    }
    let declaration = node(resolution, declaration_id)?;
    if declaration["kind"] != "declaration"
        || !matches!(declaration["form"].as_str(), Some("theorem" | "lemma"))
    {
        return Err(Error::new(0, "explicit.block: expected a proved claim"));
    }
    let mut body = Body {
        resolution,
        lines: vec![],
        terms,
        named: referenced_introductions(resolution, terms)?,
    };
    body.block(declaration_id, 0)?;
    Ok(body.lines)
}

struct Body<'a> {
    resolution: &'a Value,
    terms: &'a HashMap<String, super::emit::Derived>,
    lines: Lines,
    named: HashSet<&'a str>,
}

// The statement itself already mentions each quantified variable. Only
// later references require a witness name in the generated proof. MIR emits
// edges in proof order, so introducing the same goal binder in a sibling
// branch starts a new, independent sequence of uses.
fn referenced_introductions<'a>(
    resolution: &'a Value,
    terms: &HashMap<String, super::emit::Derived>,
) -> Result<HashSet<&'a str>> {
    // A checked implicit conclusion is emitted as its proof term. The
    // resolver has already substituted chosen witnesses throughout that
    // obligation, so names used only by its written expression need no let.
    // Explicit steps and their proof arguments still require local names.
    let mut substituted = HashSet::new();
    for step in terms.keys() {
        if !matches!(
            node(resolution, step)?["form"].as_str(),
            Some("conclusion" | "since")
        ) {
            continue;
        }
        let mut pending = targets(resolution, step, "expression")?;
        while let Some(expr) = pending.pop() {
            if substituted.insert(expr) {
                for child in node(resolution, expr)?["args"]
                    .as_array()
                    .ok_or_else(malformed)?
                {
                    pending.push(child.as_str().ok_or_else(malformed)?);
                }
            }
        }
    }
    let mut introduced = HashMap::new();
    let mut used = HashSet::new();
    for edge in resolution["mir"]["edges"]
        .as_array()
        .ok_or_else(malformed)?
    {
        let target = edge["to"].as_str().ok_or_else(malformed)?;
        if edge["role"] == "instantiates" {
            introduced.insert(target, edge["from"].as_str().ok_or_else(malformed)?);
        } else if edge["role"] == "refers"
            && !substituted.contains(edge["from"].as_str().ok_or_else(malformed)?)
        {
            if let Some(&step) = introduced.get(target) {
                used.insert(step);
            }
        }
    }
    Ok(used)
}

impl Body<'_> {
    fn offset(&self, owner: &str) -> usize {
        let r = self.resolution;
        node(r, owner)
            .ok()
            .and_then(|n| n["origin"].as_str())
            .and_then(|id| node(r, id).ok())
            .and_then(|n| n["span"][0].as_u64())
            .unwrap_or_default() as usize
    }

    fn error(&self, owner: &str, message: &str) -> Error {
        Error::new(self.offset(owner), format!("explicit.block: {message}"))
    }

    fn line(&mut self, depth: usize, owner: &str, text: impl Into<String>) -> Result<()> {
        let text = text.into();
        if text.is_empty() || text.contains(['\n', '\r', '\0']) {
            return Err(self.error(owner, "expected one generated proof line"));
        }
        self.lines.push((depth, text, owner.to_owned()));
        Ok(())
    }

    fn binder(&self, id: &str, role: &str) -> Result<String> {
        let row = node(self.resolution, id)?;
        if row["kind"] != "binder" || row["role"] != role || row["status"] != "resolved" {
            return Err(self.error(id, "invalid proof binder"));
        }
        quote(row["name"].as_str().unwrap_or_default())
    }

    fn reference(&self, step: &str) -> Result<String> {
        let r = self.resolution;
        let usage = one(r, step, "uses")?;
        let source = node(r, usage)?;
        let target = node(r, one(r, usage, "refers")?)?;
        if source["kind"] != "use"
            || source["status"] != "bound"
            || source["name"] != target["name"]
            || !matches!(target["kind"].as_str(), Some("binder" | "declaration"))
        {
            return Err(self.error(step, "unresolved proof reference"));
        }
        Ok(crate::target_mir::quoted(crate::target_mir::name(target)?))
    }

    // Only the private derivation engine can supply a candidate term.
    // The public explicit path always renders the written reason itself.
    fn term(&self, step: &str) -> Result<String> {
        if let Some(term) = self.terms.get(step) {
            return Ok(term.term.clone());
        }
        reasons::render(self.resolution, one(self.resolution, step, "reason")?)
    }

    fn finish(&mut self, depth: usize, step: &str) -> Result<()> {
        let proof = self.term(step)?;
        if let Some(target) = self.terms.get(step).and_then(|p| p.comparison.as_ref()) {
            self.line(depth, step, "calc")?;
            self.line(depth + 1, step, format!("{target} := {proof}"))
        } else {
            self.line(depth, step, format!("exact {proof}"))
        }
    }

    fn block(&mut self, owner: &str, depth: usize) -> Result<()> {
        let r = self.resolution;
        let steps = targets(r, owner, "step")?;
        let Some((&last, actions)) = steps.split_last() else {
            return Err(self.error(owner, "missing proof"));
        };
        for &step in actions {
            self.action(step, depth)?;
        }
        match self.form(last)? {
            "by" => self.finish(depth, last),
            "chain" => self.chain(last, depth),
            "parts" | "directions" | "cases" | "induction" => self.split(last, depth),
            "conclusion" | "since" if self.terms.contains_key(last) => self.finish(depth, last),
            "conclusion" | "since" => Err(Error::new(
                self.offset(last),
                "explicit.search: conclusion requires proof search",
            )),
            _ => Err(self.error(last, "missing explicit proof finish")),
        }
    }

    fn form<'a>(&'a self, step: &str) -> Result<&'a str> {
        let row = node(self.resolution, step)?;
        if row["kind"] != "step" || row["status"] != "unchecked" {
            return Err(self.error(step, "invalid proof step"));
        }
        row["form"]
            .as_str()
            .ok_or_else(|| self.error(step, "missing proof form"))
    }

    fn action(&mut self, step: &str, depth: usize) -> Result<()> {
        let r = self.resolution;
        let row = node(r, step)?;
        let bound = targets(r, step, "binds")?;
        match self.form(step)? {
            "take" => {
                let name = match bound.as_slice() {
                    [x] => self.binder(x, "element")?,
                    [] => self.binder(one(r, step, "instantiates")?, "quantifier")?,
                    _ => return Err(self.error(step, "invalid universal introduction")),
                };
                self.line(depth, step, format!("intro {name}"))
            }
            "choose" => {
                let id = one(r, step, "instantiates")?;
                let name = self.binder(id, "quantifier")?;
                let Some(domain @ ("ℕ" | "ℝ")) = node(r, id)?["type"].as_str() else {
                    return Err(self.error(step, "expected a scalar witness"));
                };
                let term = expression(r, one(r, step, "witness")?)?;
                if !self.named.contains(step) {
                    // The next authored step must discharge this subgoal.
                    return self.line(depth, step, format!("refine ⟨{term}, ?_⟩"));
                }
                // Give later steps a reducible name for the chosen value.
                // The witness is evaluated in the old scope, with no new axiom.
                self.line(depth, step, format!("let {name} : {domain} := {term}"))?;
                self.line(depth, step, format!("apply _root_.Exists.intro {name}"))
            }
            "obtain" => {
                let [x, h] = bound.as_slice() else {
                    return Err(self.error(step, "expected a witness and its property"));
                };
                let witness = self.binder(x, "witness")?;
                let property = self.binder(h, "property")?;
                let fact = self.reference(step)?;
                self.line(depth, step, format!("apply _root_.Exists.elim {fact}"))?;
                self.line(depth, step, format!("intro {witness} {property}"))
            }
            "assume" | "have" => {
                let id = one(r, step, "binds")?;
                let prop = expression(r, one(r, id, "proposition")?)?;
                if row["form"] == "assume" {
                    let h = self.binder(id, "premise")?;
                    return self.line(depth, step, format!("intro ({h} : {prop})"));
                }
                let name = self.binder(id, "fact")?;
                let head = format!("have {name} : {prop} :=");
                if targets(r, step, "step")?.is_empty() {
                    let term = self.term(step)?;
                    self.line(depth, step, format!("{head} {term}"))
                } else {
                    self.line(depth, step, format!("{head} by"))?;
                    self.block(step, depth + 1)
                }
            }
            "contradiction" => {
                let name = self.binder(one(r, step, "binds")?, "contradiction")?;
                self.line(depth, step, "apply _root_.Classical.byContradiction")?;
                self.line(depth, step, format!("intro {name}"))
            }
            "prove" => match row["side"].as_str() {
                Some("left") => self.line(depth, step, "apply _root_.Or.inl"),
                Some("right") => self.line(depth, step, "apply _root_.Or.inr"),
                _ => Err(self.error(step, "missing disjunction side")),
            },
            _ => Err(self.error(step, "unknown proof action")),
        }
    }

    fn chain(&mut self, owner: &str, depth: usize) -> Result<()> {
        let r = self.resolution;
        self.line(depth, owner, "calc")?;
        let mut prior = None;
        for step in targets(r, owner, "step")? {
            if self.form(step)? != "comparison" {
                return Err(self.error(step, "expected a calculation link"));
            }
            let Some(op @ ("=" | "<" | "≤")) = node(r, step)?["op"].as_str() else {
                return Err(self.error(step, "unknown comparison"));
            };
            let left = one(r, step, "left")?;
            let right = one(r, step, "right")?;
            // An inherited endpoint shares the exact preceding node. Retain a
            // repeated written expression even when mathematically identical.
            let lhs = if prior == Some(left) {
                "_".into()
            } else {
                expression(r, left)?
            };
            let rhs = expression(r, right)?;
            let term = self.term(step)?;
            self.line(depth + 1, step, format!("{lhs} {op} {rhs} := {term}"))?;
            prior = Some(right);
        }
        if prior.is_none() {
            return Err(self.error(owner, "empty calculation"));
        }
        Ok(())
    }

    // Read the checked branch kind to distinguish order from disjunction.
    // No source spelling from the syntax tree reaches the generated line.
    fn order_split(&self, step: &str) -> Result<bool> {
        let r = self.resolution;
        let syntax = |value: &Value| {
            node(
                r,
                value
                    .as_str()
                    .ok_or_else(|| self.error(step, "missing branch syntax"))?,
            )
        };
        let finish = syntax(&node(r, step)?["origin"])?;
        let cases = syntax(&finish["children"][0])?;
        let labels = syntax(
            cases["children"]
                .as_array()
                .and_then(|children| children.last())
                .ok_or_else(|| self.error(step, "missing case labels"))?,
        )?;
        match syntax(&labels["children"][0])?["kind"].as_str() {
            Some("strict") => Ok(true),
            Some("NAME") => Ok(false),
            _ => Err(self.error(step, "unknown case labels")),
        }
    }

    fn split(&mut self, step: &str, depth: usize) -> Result<()> {
        let r = self.resolution;
        let branches = targets(r, step, "branch")?;
        let [first, second] = branches.as_slice() else {
            return Err(self.error(step, "expected two branches"));
        };
        for (i, id) in branches.iter().enumerate() {
            let branch = node(r, id)?;
            if branch["kind"] != "branch" || branch["index"] != i {
                return Err(self.error(step, "invalid branch order"));
            }
        }
        let (head, left, right) = match self.form(step)? {
            "parts" => ("apply _root_.And.intro".into(), "·".into(), "·".into()),
            "directions" => ("apply _root_.Iff.intro".into(), "·".into(), "·".into()),
            "cases" => {
                let fact = self.reference(step)?;
                let a = self.binder(one(r, first, "binds")?, "case")?;
                let b = self.binder(one(r, second, "binds")?, "case")?;
                if self.order_split(step)? {
                    (
                        format!("rcases _root_.lt_or_eq_of_le {fact} with {a} | {b}"),
                        "·".into(),
                        "·".into(),
                    )
                } else {
                    // Eliminating the proof as an argument keeps the original
                    // disjunction available to either branch.
                    (
                        format!("apply _root_.Or.elim {fact}"),
                        format!("· intro {a}"),
                        format!("· intro {b}"),
                    )
                }
            }
            "induction" => {
                let n = self.reference(step)?;
                let bound = targets(r, second, "binds")?;
                let [k, ih] = bound.as_slice() else {
                    return Err(self.error(step, "missing successor binders"));
                };
                let pred = self.binder(k, "predecessor")?;
                let hypothesis = self.binder(ih, "induction")?;
                (
                    format!("induction {n} with"),
                    "| zero =>".into(),
                    format!("| succ {pred} {hypothesis} =>"),
                )
            }
            _ => return Err(self.error(step, "unknown proof split")),
        };
        self.line(depth, step, head)?;
        self.line(depth, first, left)?;
        self.block(first, depth + 1)?;
        self.line(depth, second, right)?;
        self.block(second, depth + 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir;

    fn lines(source: &str) -> Result<Lines> {
        let resolved = mir::resolve(source, "Block")?;
        assert_eq!(resolved["complete"], true, "{}", resolved["diagnostics"]);
        render(
            &resolved,
            resolved["declarations"][0]["id"].as_str().unwrap(),
        )
    }

    fn rejected(source: &str, code: &str) {
        let resolved = mir::resolve(source, "Block").unwrap();
        let diagnostics = resolved["diagnostics"].as_array().unwrap();
        assert!(
            diagnostics.iter().any(|d| d["code"] == code),
            "{diagnostics:?}"
        );
        assert!(render(
            &resolved,
            resolved["declarations"][0]["id"].as_str().unwrap()
        )
        .is_err());
    }

    #[test]
    fn preserves_witness_scope() {
        let source = "lemma witness
let P : ℕ → Prop
assume e : ∃ a : ℕ, P(a)
show ∃ y : ℕ, P(y)
proof
obtain x, h from e
choose y = x
have localFact : P(y)
proof
by h
end
by localFact
end";
        let body = lines(source).unwrap();
        assert_eq!(body[0].1, "apply _root_.Exists.elim «e»");
        assert_eq!(body[1].1, "intro «x» «h»");
        assert_eq!(body[0].2, body[1].2);
        assert_eq!(body[2].1, "let «y» : ℕ := «x»");
        assert_eq!(body[3].1, "apply _root_.Exists.intro «y»");
        assert_eq!(body[2].2, body[3].2);
        assert!(body[4].1.contains("«P» «y»"));
        assert_eq!(body[5].1, "exact «h»");
        assert_eq!(body[5].0, 1);
        assert_eq!(body[6].1, "exact «localFact»");
        assert_eq!(body[6].0, 0);
        rejected(
            &source.replace("choose y = x", "choose y = y"),
            "scope.unbound",
        );
        let nested = "lemma repack
assume e : ∃ a : ℕ, ∃ b : ℕ, a = b
show ∃ x : ℕ, ∃ y : ℕ, x = y
proof
obtain m, h from e
obtain n, p from h
choose m
choose n
by p
end";
        assert_eq!(lines(nested).unwrap()[2].1, "apply _root_.Exists.elim «h»");
        rejected(
            &nested.replace("choose n", "choose m"),
            "proof.reason_type_mismatch",
        );
    }

    #[test]
    fn keeps_branch_evidence() {
        let source = "lemma original
let P, Q : Prop
assume e : P ∨ Q
show P ∨ Q
proof
cases e
case left p
by e
case right q
by e
end";
        let body = lines(source).unwrap();
        assert_eq!(body[0].1, "apply _root_.Or.elim «e»");
        assert_eq!(body[1].1, "· intro «p»");
        assert_eq!(body[3].1, "· intro «q»");
        assert_ne!(body[1].2, body[3].2);
        for i in [2, 4] {
            assert_eq!(body[i].0, 1);
            assert_eq!(body[i].1, "exact «e»");
        }
        rejected(
            &source.replace("right q\nby e", "right q\nby p"),
            "scope.unbound",
        );
        let branches = "lemma separateWitnesses
let P : ℕ → Prop
assume either : (∃ n : ℕ, P(n)) ∨ (∃ m : ℕ, P(m))
show ∃ r : ℕ, P(r)
proof
cases either
case left a
obtain k, h from a
choose k
by h
case right b
obtain k, h from b
choose k
by h
end";
        let body = lines(branches).unwrap();
        for label in ["a", "b"] {
            let elim = format!("apply _root_.Exists.elim «{label}»");
            assert!(body
                .iter()
                .any(|(depth, text, _)| *depth == 1 && text == &elim));
        }
        rejected(&branches.replace("from b", "from a"), "scope.unbound");

        let inductive = "lemma reuse
show ∀ n : ℕ, ∃ m : ℕ, m = m
proof
take n
induction n
case zero
choose 0
by reflexivity
case successor k ih
obtain j, h from ih
choose j
by h
end";
        assert!(lines(inductive)
            .unwrap()
            .iter()
            .any(|(_, text, _)| text == "apply _root_.Exists.elim «ih»"));
    }

    #[test]
    fn follows_written_calculations() {
        let source = "lemma compareEndpoints
let a, b, c ∈ ℝ
assume h : a ≤ b
assume k : b < c
show a < c
proof
calculation
a ≤ b by h
b < c by k
end";
        let body = lines(source).unwrap();
        assert_eq!(body[0].1, "calc");
        assert_eq!(body[1].1, "«a» ≤ «b» := «h»");
        assert_eq!(body[2].1, "«b» < «c» := «k»");
        assert_ne!(body[1].2, body[2].2);
        let inherited = lines(&source.replace("b < c by", "< c by")).unwrap();
        assert_eq!(inherited[2].1, "_ < «c» := «k»");
        rejected(&source.replace("b < c by", "a < c by"), "proof.chain_gap");
    }

    #[test]
    fn rejects_search() {
        for step in [
            "clearly P",
            "obviously P",
            "therefore P",
            "since P\nP\ntherefore P",
        ] {
            let source =
                format!("lemma search\nlet P : Prop\nassume h : P\nshow P\nproof\n{step}\nend");
            let error = lines(&source).unwrap_err();
            assert!(error.message.contains("proof search"));
            assert_eq!(&source[error.offset..], format!("{step}\nend"));
            let report = crate::explicit::compile(&source, "Search");
            assert_eq!(report["state"], "incomplete");
            assert_eq!(report["diagnostics"][0]["code"], "proof.search_required");
        }
    }

    #[test]
    fn quantified_directions() {
        // An intervening fact must not consume the implied antecedent. The
        // quantified consequent becomes current only after the assumption.
        for (quantifier, action, eliminate) in [
            ("∀", "take n", "by specialization u at (0 : ℕ)"),
            ("∃", "choose n = 0", "obtain k, hk from u\nby hk"),
        ] {
            let target = format!("{quantifier} n : ℕ, P");
            let left =
                format!("have prior : (0 : ℕ) = 0 by reflexivity\nassume h : P\n{action}\nby h");
            let right = format!("assume u : {target}\n{eliminate}");
            for (goal, forward, backward) in [
                (format!("P ↔ ({target})"), &left, &right),
                (format!("({target}) ↔ P"), &right, &left),
            ] {
                let source = format!(
                    "lemma t\nlet P : Prop\nshow {goal}\nproof\nforward\n{forward}\nbackward\n{backward}\nend"
                );
                let body = lines(&source).unwrap();
                let introduction = if quantifier == "∀" {
                    "intro «n»"
                } else {
                    "refine ⟨(0 : ℕ), ?_⟩"
                };
                assert!(body
                    .iter()
                    .any(|(d, line, _)| *d == 1 && line == introduction));
                rejected(
                    &source.replace(action, &action.replace(" n", " z")),
                    "proof.quantifier",
                );
                rejected(&source.replace("have prior", "have n"), "scope.capture");
            }
        }
    }
}
