//! Bounded local comparisons of typed source obligations. These checks never
//! discharge an obligation or establish correspondence with checked Lean terms.

use serde_json::{json, Value};
use std::collections::HashMap;

type Result<T> = std::result::Result<T, &'static str>;
const WORK: usize = 4096;
const LIMIT: &str = "scope.limit";
const MISSING: &str = "proof.missing_premise";
const MISMATCH: &str = "proof.reason_type_mismatch";

fn visit(depth: usize, work: &mut usize) -> Result<()> {
    if depth >= 96 || *work == 0 {
        return Err(LIMIT);
    }
    *work -= 1;
    Ok(())
}

fn expect(valid: bool, code: &'static str) -> Result<()> {
    valid.then_some(()).ok_or(code)
}

/// Free references retain exact identities. Only a quantifier's bound
/// occurrences can be matched by their relative positions.
pub(crate) fn alpha(left: &Value, right: &Value) -> bool {
    fn compare<'a>(a: &'a Value, b: &'a Value, stack: &mut Vec<(&'a Value, &'a Value)>) -> bool {
        if a[0] != b[0] || a[1] != b[1] {
            return false;
        }
        match a[0].as_str() {
            Some("∀" | "∃") => {
                stack.push((&a[2], &b[2]));
                let equal = a[3] == b[3] && compare(&a[4], &b[4], stack);
                stack.pop();
                equal
            }
            Some("reference") => {
                let l = stack.iter().rposition(|(id, _)| **id == a[2]);
                let r = stack.iter().rposition(|(_, id)| **id == b[2]);
                l == r && (l.is_some() || a[2] == b[2])
            }
            Some("number") => a == b,
            _ => match (a.as_array(), b.as_array()) {
                (Some(x), Some(y)) => {
                    x.len() == y.len() && x.iter().zip(y).skip(2).all(|(u, v)| compare(u, v, stack))
                }
                _ => false,
            },
        }
    }
    compare(left, right, &mut Vec::new())
}

/// A closed arithmetic calculation can justify the same Lean rfl term
/// as syntactically identical endpoints. Stay within checked arithmetic.
/// No variable is assigned a value and no proof comes from this evaluator.
fn integer_value(term: &Value, ty: &str, depth: usize, work: &mut usize) -> Option<i128> {
    visit(depth, work).ok()?;
    let [op, domain, args @ ..] = term.as_array()?.as_slice() else {
        return None;
    };
    if domain != ty {
        return None;
    }
    let eval = |t: &Value, work: &mut usize| integer_value(t, ty, depth + 1, work);
    match (op.as_str()?, args) {
        ("number", [n]) => n.as_str()?.parse::<i128>().ok().filter(|v| *v >= 0),
        ("neg", [x]) if ty == "ℤ" => eval(x, work)?.checked_neg(),
        ("↑ℤ", [x]) if ty == "ℤ" => integer_value(x, "ℕ", depth + 1, work),
        ("+", [x, y]) => eval(x, work)?.checked_add(eval(y, work)?),
        ("*", [x, y]) => eval(x, work)?.checked_mul(eval(y, work)?),
        ("^ 2", [x]) => eval(x, work)?.checked_pow(2),
        ("-", [x, y]) => {
            let d = eval(x, work)?.checked_sub(eval(y, work)?)?;
            Some(if ty == "ℕ" { d.max(0) } else { d })
        }
        _ => None,
    }
}

pub(crate) fn reflexive(goal: &Value) -> bool {
    let (a, b) = (&goal[2], &goal[3]);
    if !matches!(goal[0].as_str(), Some("=" | "≤")) || a[1] != b[1] {
        return false;
    }
    if alpha(a, b) {
        return true;
    }
    let Some(ty @ ("ℕ" | "ℤ")) = a[1].as_str() else {
        return false;
    };
    if goal[0] != "=" {
        return false;
    }
    let mut work = WORK;
    integer_value(a, ty, 0, &mut work)
        .is_some_and(|x| integer_value(b, ty, 0, &mut work) == Some(x))
}

pub(super) struct Logic<'a> {
    pub(super) nodes: HashMap<&'a str, &'a Value>,
    edges: HashMap<&'a str, HashMap<&'a str, Vec<&'a str>>>,
}

impl<'a> Logic<'a> {
    pub(super) fn new(mir: &'a Value) -> Self {
        let mut nodes = HashMap::new();
        let mut edges: HashMap<_, HashMap<_, Vec<_>>> = HashMap::new();
        for node in ["nodes", "syntax"]
            .iter()
            .flat_map(|key| mir[*key].as_array().into_iter().flatten())
        {
            if let Some(id) = node["id"].as_str() {
                nodes.insert(id, node);
            }
        }
        for edge in mir["edges"].as_array().into_iter().flatten() {
            if let (Some(from), Some(role), Some(to)) = (
                edge["from"].as_str(),
                edge["role"].as_str(),
                edge["to"].as_str(),
            ) {
                edges
                    .entry(from)
                    .or_default()
                    .entry(role)
                    .or_default()
                    .push(to);
            }
        }
        Self { nodes, edges }
    }

    pub(super) fn targets(&self, key: &str, role: &str) -> &[&'a str] {
        self.edges
            .get(key)
            .and_then(|group| group.get(role))
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    pub(super) fn expression(&self, id: &str) -> Result<Value> {
        self.read(id, 0, &mut { WORK })
    }

    fn read(&self, id: &str, depth: usize, work: &mut usize) -> Result<Value> {
        visit(depth, work)?;
        let row = self.nodes.get(id).ok_or("scope.unbound")?;
        match row["status"].as_str() {
            Some("resolved") => {}
            Some("unknown") => return Err("scope.unbound"),
            Some("ambiguous") => return Err("type.ambiguous"),
            _ => return Err("type.mismatch"),
        }
        let op = row["op"].as_str().ok_or("type.mismatch")?;
        let typ = row["type"].as_str().ok_or("type.mismatch")?;
        let mut term = vec![json!(op), json!(typ)];
        match op {
            "number" => term.push(row["value"].clone()),
            "reference" => term.push(row["ref"].clone()),
            "∀" | "∃" => {
                let key = row["binder"].as_str().ok_or("scope.unbound")?;
                let binder = self.nodes.get(key).ok_or("scope.unbound")?;
                term.extend([json!(key), binder["type"].clone()]);
            }
            _ => {}
        }
        for arg in row["args"].as_array().ok_or("type.mismatch")? {
            let child = self.read(arg.as_str().ok_or("scope.unbound")?, depth + 1, work)?;
            if op == "annotate" {
                return Ok(child);
            }
            term.push(child);
        }
        Ok(Value::Array(term))
    }

    pub(super) fn same(&self, left: &Value, right: &Value) -> Result<bool> {
        Ok(alpha(&self.reduce(left)?, &self.reduce(right)?))
    }

    pub(super) fn reduce(&self, term: &Value) -> Result<Value> {
        self.normalize(term, None, 0, &mut { WORK })
    }

    /// Instantiate one scalar parameter while visiting its body. Binder IDs
    /// are unique syntax occurrences. A supplied value is evaluated outside
    /// the substitution, and repeated uses consume work before copying.
    fn normalize(
        &self,
        term: &Value,
        substitution: Option<(&str, &Value)>,
        depth: usize,
        work: &mut usize,
    ) -> Result<Value> {
        visit(depth, work)?;
        let op = term[0].as_str().ok_or("type.mismatch")?;
        let typ = term[1].as_str().ok_or("type.mismatch")?;
        if op == "reference" {
            let id = term[2].as_str().ok_or("scope.unbound")?;
            if let Some((_, value)) = substitution.filter(|(key, _)| *key == id) {
                expect(value[1] == typ, "type.mismatch")?;
                return self.normalize(value, None, depth + 1, work);
            }
            if let ([body], []) = (self.targets(id, "body"), self.targets(id, "binds")) {
                let value = self.read(body, depth + 1, work)?;
                return self.normalize(&value, None, depth + 1, work);
            }
            return Ok(term.clone());
        }
        if op == "number" {
            return Ok(term.clone());
        }
        if matches!(op, "∀" | "∃") {
            let active = substitution.filter(|(id, _)| term[2] != *id);
            let body = self.normalize(&term[4], active, depth + 1, work)?;
            return Ok(Value::Array(vec![
                term[0].clone(),
                term[1].clone(),
                term[2].clone(),
                term[3].clone(),
                body,
            ]));
        }
        let mut values = vec![json!(op), json!(typ)];
        for arg in term.as_array().ok_or("type.mismatch")?.iter().skip(2) {
            values.push(self.normalize(arg, substitution, depth + 1, work)?);
        }
        let result = Value::Array(values);
        if op != "apply" && op != "∈" {
            return Ok(result);
        }
        let (f, x) = if op == "apply" {
            (&result[2], &result[3])
        } else {
            (&result[3], &result[2])
        };
        match f[0].as_str() {
            Some("reference") => {
                let id = f[2].as_str().ok_or("scope.unbound")?;
                if let ([body], [parameter]) = (self.targets(id, "body"), self.targets(id, "binds"))
                {
                    let value = self.read(body, depth + 1, work)?;
                    return self.normalize(&value, Some((parameter, x)), depth + 1, work);
                }
            }
            Some("∘") if op == "apply" => {
                let (_, middle) = f[3][1]
                    .as_str()
                    .and_then(|s| s.split_once(" → "))
                    .ok_or("type.mismatch")?;
                let nested = json!(["apply", typ, f[2], ["apply", middle, f[3], x]]);
                return self.normalize(&nested, None, depth + 1, work);
            }
            Some("∩" | "∪") if op == "∈" => {
                let connective = if f[0] == "∩" { "∧" } else { "∨" };
                let parts = json!([
                    connective,
                    "Prop",
                    ["∈", "Prop", x, f[2]],
                    ["∈", "Prop", x, f[3]]
                ]);
                return self.normalize(&parts, None, depth + 1, work);
            }
            _ => {}
        }
        Ok(result)
    }

    fn infer(&self, reason: &str, rule: &str, item: &Value, goal: &Value) -> Result<Value> {
        let uses = self.targets(reason, "uses");
        let fact = |position: usize| {
            let usage = uses.get(position).ok_or(MISSING)?;
            let target = self
                .targets(usage, "refers")
                .first()
                .ok_or("scope.unbound")?;
            item["premises"].get(*target).ok_or(MISSING)
        };
        let first = self.reduce(fact(0)?)?;
        match rule {
            "inclusion" => {
                expect(first[0] == "⊆", "proof.inclusion")?;
                // Unfolding can erase the subject of membership. Use the
                // declared premise first, exactly as for a named set.
                let written = fact(1)?;
                let member = if written[0] == "∈" && alpha(&written[3], &first[2]) {
                    written.clone()
                } else {
                    self.reduce(written)?
                };
                expect(
                    member[0] == "∈" && alpha(&member[3], &first[2]),
                    "proof.inclusion",
                )?;
                self.reduce(&json!(["∈", "Prop", member[2], first[3]]))
            }
            "specialization" => {
                let arg = self.reduce(&item["arguments"][0])?;
                expect(
                    first[0] == "∀" && first[3] == arg[1],
                    "proof.specialization",
                )?;
                let key = first[2].as_str().ok_or("proof.specialization")?;
                self.normalize(&first[4], Some((key, &arg)), 0, &mut { WORK })
            }
            "implication" => {
                expect(
                    first[0] == "→" && alpha(&first[2], &self.reduce(fact(1)?)?),
                    "proof.implication",
                )?;
                Ok(first[3].clone())
            }
            "contradiction" => {
                expect(
                    first[0] == "¬" && alpha(&first[2], &self.reduce(fact(1)?)?),
                    "proof.negation",
                )?;
                Ok(json!(["⊥", "Prop"]))
            }
            "conjunction" => Ok(json!(["∧", "Prop", first, self.reduce(fact(1)?)?])),
            "first" | "second" => {
                expect(first[0] == "∧", "proof.conjunct")?;
                Ok(first[if rule == "first" { 2 } else { 3 }].clone())
            }
            "forward" | "backward" => {
                expect(first[0] == "↔", "proof.equivalence")?;
                let (a, b) = if rule == "forward" { (2, 3) } else { (3, 2) };
                Ok(json!(["→", "Prop", first[a], first[b]]))
            }
            "falsity" => {
                expect(first[0] == "⊥", "proof.falsity")?;
                Ok(goal.clone())
            }
            "" => Ok(first),
            _ => Err("proof.unsupported"),
        }
    }

    fn check_reason(
        &self,
        item: &Value,
        row: &Value,
        id: &str,
        mismatch: &mut Option<(Value, Value)>,
    ) -> Result<()> {
        let text = row["value"].as_str().unwrap_or_default();
        let form = row["form"].as_str().unwrap_or_default();
        let uses = self.targets(id, "uses");
        let direct = matches!(form, "application" | "explicit")
            && uses
                .first()
                .and_then(|usage| self.nodes.get(usage))
                .is_some_and(|usage| {
                    usage["status"] == "bound"
                        && usage["name"] == text.strip_prefix("Lean ").unwrap_or(text)
                });
        if form == "scalar" {
            let goal = self.reduce(&item["goal"])?;
            let mut facts = Vec::with_capacity(uses.len());
            for usage in uses {
                let key = self
                    .targets(usage, "refers")
                    .first()
                    .ok_or("scope.unbound")?;
                let fact = item["premises"].get(*key).ok_or(MISSING)?;
                facts.push(self.reduce(fact)?);
            }
            return super::scalar::check(text, &goal, &facts);
        }
        if !matches!(form, "method" | "logic") && !direct {
            return Ok(());
        }
        let goal = self.reduce(&item["goal"])?;
        if direct || form == "logic" {
            // Closed declarations with missing evidence receive a dependency
            // diagnostic after earlier declaration outcomes are known. Local
            // facts with holes also cannot be used to discharge a premise.
            let mut pending_dependency = false;
            for usage in uses {
                let key = self
                    .targets(usage, "refers")
                    .first()
                    .ok_or("scope.unbound")?;
                if item["premises"].get(*key).is_none() {
                    let target = self.nodes.get(key).ok_or(MISSING)?;
                    if target["kind"] == "binder" && target["role"] == "fact" {
                        return Err("proof.incomplete_dependency");
                    }
                    expect(
                        target["kind"] == "declaration"
                            && matches!(target["form"].as_str(), Some("theorem" | "lemma"))
                            && self.targets(key, "binds").is_empty(),
                        MISSING,
                    )?;
                    pending_dependency = true;
                }
            }
            if pending_dependency {
                return Ok(());
            }
            let rule = if direct {
                ""
            } else {
                text.split_whitespace().next().ok_or(MISSING)?
            };
            let conclusion = self.infer(id, rule, item, &goal)?;
            if !alpha(&conclusion, &goal) {
                *mismatch = Some((goal, conclusion));
                return Err(MISMATCH);
            }
            return Ok(());
        }
        match text {
            "reflexivity" => expect(reflexive(&goal), "proof.reflexivity"),
            "adding one" => expect(
                goal[0] == "<" && goal[3] == successor(&goal[2]),
                "proof.adding_one",
            ),
            "nonnegativity of natural numbers" => expect(
                goal[0] == "≤" && goal[2] == json!(["number", "ℕ", "0"]),
                "proof.natural",
            ),
            "monotonicity of the successor" => {
                let premises = item["premises"].as_object().ok_or(MISSING)?;
                for (key, premise) in premises {
                    if self
                        .nodes
                        .get(key.as_str())
                        .is_some_and(|n| n["kind"] == "binder")
                    {
                        let p = self.reduce(premise)?;
                        if p[0] == "≤"
                            && p[2][1] == "ℕ"
                            && goal == json!(["≤", "Prop", successor(&p[2]), successor(&p[3])])
                        {
                            return Ok(());
                        }
                    }
                }
                Err("proof.successor")
            }
            _ => Ok(()), // The obligation awaits proof construction and kernel replay.
        }
    }
}

fn successor(x: &Value) -> Value {
    json!(["+", x[1], x, ["number", x[1], "1"]])
}

/// Recover exactly the types compared by the local checker. Replaying the
/// scoped obligation also retains the arguments of a specialization.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn reason_types(mir: &Value, item: &Value) -> Option<(Value, Value)> {
    let logic = Logic::new(mir);
    let id = item["reason"].as_str()?;
    let row = logic.nodes.get(id)?;
    let mut mismatch = None;
    if logic.check_reason(item, row, id, &mut mismatch) == Err(MISMATCH) {
        mismatch
    } else {
        None
    }
}

pub(super) fn check(mir: &Value, obligations: &mut [Value], diagnostics: &mut Vec<Value>) {
    let logic = Logic::new(mir);
    for item in obligations {
        let Some(id) = item["reason"].as_str() else {
            continue;
        };
        let Some(row) = logic.nodes.get(id) else {
            continue;
        };
        let checked = if row["form"] == "replacement" {
            super::replacement::select(&logic, item, id)
                .map(|evidence| item["replacement"] = evidence)
        } else {
            logic.check_reason(item, row, id, &mut None)
        };
        if let Err(code) = checked {
            let mut issue = json!({"origin": row["origin"], "code": code});
            if row["form"] == "replacement" {
                issue["message"] = json!(super::replacement::message(code));
            }
            if row["form"] == "scalar"
                && (code == super::rational::MISSING
                    || super::rational::reason(row["value"].as_str().unwrap_or_default()))
            {
                issue["message"] = json!(super::rational::message(code));
                if code == super::rational::MISSING {
                    if let Ok(goal) = logic.reduce(&item["goal"]) {
                        let required = if let Some(fact) = super::scalar::required_nonzero(&goal) {
                            issue["message"] = json!(
                                "Show that the real denominator is nonzero before cancellation."
                            );
                            fact
                        } else {
                            json!(super::rational::nonzero(&goal))
                        };
                        issue["expected"] = required.clone();
                        item["required"] = required;
                    }
                }
            }
            if code == "proof.reflexivity" && item["goal"][0] == "=" {
                if let Some(domain @ ("ℕ" | "ℤ")) = item["goal"][2][1].as_str() {
                    issue["message"] = json!(format!(
                        "Reflexivity could not establish this equality over {domain}."
                    ));
                }
            }
            diagnostics.push(issue);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alpha_comparison_retains_free_ids_binder_position_and_domain() {
        let nested = |x: &str, y: &str, left: &str, right: &str| {
            json!([
                "∀",
                "Prop",
                x,
                "ℕ",
                [
                    "∃",
                    "Prop",
                    y,
                    "ℕ",
                    [
                        "=",
                        "Prop",
                        ["reference", "ℕ", left],
                        ["reference", "ℕ", right]
                    ]
                ]
            ])
        };
        let first = nested("x", "y", "x", "z");
        assert!(alpha(&first, &nested("u", "v", "u", "z")));
        assert!(!alpha(&first, &nested("u", "v", "v", "z")));
        assert!(!alpha(&first, &nested("u", "z", "u", "z")));
        assert!(!alpha(&first, &nested("u", "v", "u", "w")));
        let mut different_domain = first.clone();
        different_domain[4][3] = json!("ℝ");
        assert!(!alpha(&first, &different_domain));
    }

    #[test]
    fn specialization_preserves_free_references_and_checks_argument_type() {
        let mir = json!({"nodes":[], "edges":[
            {"from":"r","role":"uses","to":"u"}, {"from":"u","role":"refers","to":"p"}
        ]});
        let logic = Logic::new(&mir);
        let mut obligation = json!({
            "arguments":[["reference","ℕ","y"]],
            "premises":{"p":["∀","Prop","x","ℕ",["∃","Prop","z","ℕ",["=","Prop",
                ["reference","ℕ","x"],["reference","ℕ","z"]]]]}
        });
        let result = logic
            .infer("r", "specialization", &obligation, &Value::Null)
            .unwrap();
        assert_eq!(
            result,
            json!([
                "∃",
                "Prop",
                "z",
                "ℕ",
                [
                    "=",
                    "Prop",
                    ["reference", "ℕ", "y"],
                    ["reference", "ℕ", "z"]
                ]
            ])
        );
        obligation["arguments"][0][1] = json!("ℝ");
        assert_eq!(
            logic.infer("r", "specialization", &obligation, &Value::Null),
            Err("proof.specialization")
        );
    }

    #[test]
    fn expansion_limit_cannot_be_mistaken_for_equality() {
        let mir = json!({
            "nodes":[{"id":"r","op":"reference","type":"ℕ","ref":"constant","args":[],"status":"resolved"}],
            "edges":[{"from":"constant","role":"body","to":"r"}]
        });
        let logic = Logic::new(&mir);
        let cycle = logic.expression("r").unwrap();
        assert_eq!(logic.same(&cycle, &cycle), Err(LIMIT));
    }
}
