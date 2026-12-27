//! Resolve expressions from the parsed tree. This catalog records requested
//! mathematical structures. Lean must still confirm the actual instances.

use super::{Graph, Scope};
use serde_json::{json, Value};
use std::collections::BTreeSet;

const TYPES: [&str; 19] = [
    "Prop",
    "ℕ",
    "ℝ",
    "Set ℕ",
    "Set ℝ",
    "ℕ → ℕ",
    "ℕ → ℝ",
    "ℝ → ℕ",
    "ℝ → ℝ",
    "ℕ → Prop",
    "ℝ → Prop",
    "ℤ",
    "Set ℤ",
    "ℕ → ℤ",
    "ℤ → ℕ",
    "ℤ → ℤ",
    "ℤ → ℝ",
    "ℝ → ℤ",
    "ℤ → Prop",
];

pub(crate) fn scalar(t: &str) -> bool {
    matches!(t, "ℕ" | "ℤ" | "ℝ")
}

fn function(t: &str) -> Option<(&str, &str)> {
    let (input, output) = t.split_once(" → ")?;
    (scalar(input) && scalar(output)).then_some((input, output))
}

/// Exact signatures only. Set membership and predicate application are
/// separate even where their underlying Lean types are definitionally equal.
pub(crate) fn signature(op: &str, args: &[&str]) -> Option<String> {
    let result = match (op, args) {
        ("⊥", []) | ("¬", ["Prop"]) | ("∧" | "∨" | "↔" | "→", ["Prop", "Prop"]) => {
            "Prop"
        }
        ("∀" | "∃", [t, "Prop"]) if scalar(t) => "Prop",
        ("↑", ["ℕ"]) | ("abs", ["ℝ"]) => "ℝ",
        ("max" | "/", ["ℝ", "ℝ"]) => "ℝ",
        ("neg", ["ℤ"]) | ("↑ℤ", ["ℕ"]) => "ℤ",
        ("^ 2", [t]) if scalar(t) => t,
        ("*" | "+" | "-", [a, b]) if a == b && scalar(a) => a,
        ("<" | "≤", [a, b]) if a == b && scalar(a) => "Prop",
        ("=", [a, b])
            if a == b
                && (scalar(a)
                    || matches!(*a, "Set ℕ" | "Set ℤ" | "Set ℝ")
                    || function(a).is_some()) =>
        {
            "Prop"
        }
        ("∈", ["ℝ", "Set ℝ"] | ["ℕ", "Set ℕ"] | ["ℤ", "Set ℤ"]) => "Prop",
        ("∩" | "∪" | "⊆", [a, b]) if a == b && matches!(*a, "Set ℕ" | "Set ℤ" | "Set ℝ") => {
            if op == "⊆" {
                "Prop"
            } else {
                a
            }
        }
        ("apply", [f, t]) => {
            let (input, output) = f.split_once(" → ")?;
            if !scalar(input) || input != *t || !(scalar(output) || output == "Prop") {
                return None;
            }
            output
        }
        ("∘", [f, g]) => {
            let (middle, output) = function(f)?;
            let (input, other) = function(g)?;
            return (middle == other).then(|| format!("{input} → {output}"));
        }
        _ => return None,
    };
    Some(result.to_string())
}

fn formula(kind: &str) -> bool {
    matches!(
        kind,
        "formula"
            | "quantified"
            | "implication"
            | "disjunction"
            | "conjunction"
            | "proposition"
            | "comparison"
    )
}

pub(super) fn is_expression(kind: &str) -> bool {
    formula(kind)
        || matches!(
            kind,
            "term"
                | "intersection"
                | "sum"
                | "product"
                | "power"
                | "expression"
                | "composition"
                | "atom"
                | "absolute"
                | "maximum"
                | "cast"
                | "reference"
                | "NUM"
        )
}

struct Choice {
    inputs: Vec<String>,
    output: String,
}

impl Choice {
    fn leaf(typ: &str) -> Self {
        Self {
            inputs: vec![],
            output: typ.to_owned(),
        }
    }
}

struct Term {
    row: Value,
    operands: Vec<usize>,
    choices: Vec<Choice>,
    required: Option<String>,
    numeric: bool,
    quantifier: Option<String>,
    state: &'static str,
}

impl Term {
    fn outputs(&self) -> BTreeSet<&str> {
        self.choices.iter().map(|c| c.output.as_str()).collect()
    }
}

// Enumerate only combinations of operand types that can be produced by the
// actual operands. The catalog bounds this product even for unknown names.
fn combinations(op: &str, inputs: &[usize], terms: &[Term], default: Option<&str>) -> Vec<Choice> {
    let mut result = vec![];
    let mut consider = |types: &[&str]| {
        if default.is_some_and(|t| types.first() != Some(&t)) {
            return;
        }
        if let Some(output) = signature(op, types) {
            result.push(Choice {
                inputs: types.iter().map(|s| (*s).to_owned()).collect(),
                output,
            });
        }
    };
    match inputs {
        [] => consider(&[]),
        [a] => {
            for t in terms[*a].outputs() {
                consider(&[t]);
            }
        }
        [a, b] => {
            let right = terms[*b].outputs();
            for left in terms[*a].outputs() {
                for &other in &right {
                    consider(&[left, other]);
                }
            }
        }
        _ => unreachable!("the v1 expression catalog has arity at most two"),
    }
    result
}

// An expected type can force a literal or a subexpression. Propagate a
// requirement only when every surviving overload agrees at that position.
fn constrain(terms: &mut [Term], root: usize, expected: Option<&str>) {
    terms[root].required = expected.map(str::to_owned);
    for i in (0..terms.len()).rev() {
        let (prior, rest) = terms.split_at_mut(i);
        let term = &mut rest[0];
        if let Some(expected) = &term.required {
            term.choices.retain(|c| &c.output == expected);
        }
        for (slot, &arg) in term.operands.iter().enumerate() {
            prior[arg].required = if term.row["op"] == "annotate" {
                term.row["value"].as_str().map(str::to_owned)
            } else {
                term.choices.first().and_then(|first| {
                    let ty = &first.inputs[slot];
                    term.choices
                        .iter()
                        .all(|c| &c.inputs[slot] == ty)
                        .then(|| ty.clone())
                })
            };
        }
    }
    for i in 0..terms.len() {
        let (prior, rest) = terms.split_at_mut(i);
        let term = &mut rest[0];
        let inherits = |state| term.operands.iter().any(|&arg| prior[arg].state == state);
        term.state = if term.choices.is_empty() || term.state == "invalid" || inherits("invalid") {
            "invalid"
        } else if term.state == "unknown" || inherits("unknown") {
            "unknown"
        } else if term.choices.len() > 1 || inherits("ambiguous") {
            "ambiguous"
        } else {
            "resolved"
        };
        term.row["expected"] = json!(term.required);
        term.row["status"] = json!(term.state);
        term.row["type"] = Value::Null;
        if term.state == "resolved" {
            let choice = &term.choices[0];
            term.row["type"] = json!(choice.output);
            if !matches!(
                term.row["op"].as_str(),
                Some("reference" | "number" | "annotate")
            ) {
                let mut sig = vec![term.row["op"].clone()];
                if let Some(domain) = &term.quantifier {
                    sig.push(json!(domain));
                }
                sig.extend(choice.inputs.iter().map(|t| json!(t)));
                sig.push(json!(choice.output));
                term.row["signature"] = Value::Array(sig);
            }
        } else if term.state == "ambiguous" && term.choices.len() > 1 {
            let mut possible = BTreeSet::new();
            for choice in &term.choices {
                if choice.inputs.is_empty() {
                    possible.insert(&choice.output);
                } else {
                    possible.extend(&choice.inputs);
                }
            }
            term.row["candidates"] = json!(possible);
        }
    }
}

enum Work {
    Read(usize),
    Apply(usize, String, usize),
    Close(usize, String, String, String, bool, Scope),
}

fn canonical(symbol: &str) -> String {
    match symbol {
        "×" | "·" => "*",
        "<=" => "≤",
        other => other,
    }
    .into()
}

impl Graph<'_> {
    // Schedule the concrete operands without a recursive Rust call per
    // bracket, repeated operator or nested binder. A term stack supplies the
    // ordered arguments to each instruction.
    fn schedule(&self, node: usize, tasks: &mut Vec<Work>, bindings: &mut Scope) -> Option<Value> {
        use Work::{Apply, Close, Read};
        let c = self.children(node);
        let kind = self.kind(node);
        let unary = |tasks: &mut Vec<Work>, op: &str, arg| {
            tasks.push(Apply(node, op.into(), 1));
            tasks.push(Read(arg));
        };
        match kind {
            "reference" | "NUM" => tasks.push(Apply(
                node,
                if kind == "NUM" { "number" } else { "reference" }.into(),
                0,
            )),
            "quantified" => {
                let name = self.text(c[1]).to_owned();
                let domain = self.words(c[3]);
                let origin = self.origin(c[1]);
                let key = format!("bind:{origin}");
                let valid = bindings.get(&name).is_none();
                tasks.push(Close(
                    node,
                    self.words(c[0]),
                    key.clone(),
                    domain.clone(),
                    valid,
                    bindings.clone(),
                ));
                bindings.insert(name.clone(), (key.clone(), valid.then(|| domain.clone())));
                tasks.push(Read(c[5]));
                return Some(
                    json!({"id":key, "kind":"binder","origin":origin, "name":name,
                    "role":"quantifier", "type":domain, "status":if valid {"resolved"} else {"invalid"}}),
                );
            }
            "comparison" => {
                tasks.push(Apply(node, canonical(&self.words(c[1])), 2));
                tasks.push(Read(c[2]));
                tasks.push(Read(c[0]));
            }
            "formula" | "implication" | "disjunction" | "conjunction" | "term" | "intersection"
            | "sum" | "product" => {
                for i in (1..c.len()).rev() {
                    let tail = self.children(c[i]);
                    let origin = if i == c.len() - 1 { node } else { c[i] };
                    tasks.push(Apply(origin, canonical(self.text(tail[0])), 2));
                    tasks.push(Read(tail[1]));
                }
                tasks.push(Read(c[0]));
            }
            "composition" => {
                // Emit all functions left to right before the right fold.
                for (i, &site) in c[1..c.len() - 2].iter().enumerate() {
                    tasks.push(Apply(if i == 0 { node } else { site }, "∘".into(), 2));
                }
                for &tail in c[2..c.len() - 1].iter().rev() {
                    tasks.push(Read(self.children(tail)[1]));
                }
                tasks.push(Read(c[1]));
            }
            "cast" => unary(
                tasks,
                if self.text(c[4]) == "ℤ" {
                    "↑ℤ"
                } else {
                    "↑"
                },
                c[2],
            ),
            "maximum" => {
                let (left, right) = if c.len() == 3 { (1, 2) } else { (2, 4) };
                tasks.push(Apply(node, "max".into(), 2));
                tasks.push(Read(c[right]));
                tasks.push(Read(c[left]));
            }
            "absolute" => unary(tasks, "abs", c[1]),
            "atom" if c.len() == 5 => unary(tasks, "annotate", c[1]),
            "power" if c.len() == 2 && self.text(c[0]) == "-" => unary(tasks, "neg", c[1]),
            "power" if c.len() == 2 => unary(tasks, "^ 2", c[0]),
            "proposition" if self.text(c[0]) == "¬" => unary(tasks, "¬", c[1]),
            "proposition" if self.text(c[0]) == "⊥" => tasks.push(Apply(node, "⊥".into(), 0)),
            "expression" | "proposition" if c.len() == 2 => {
                tasks.push(Apply(node, "apply".into(), 2));
                tasks.push(Read(c[1]));
                tasks.push(Read(c[0]));
            }
            _ if c.len() == 1 => tasks.push(Read(c[0])),
            _ => tasks.push(Read(c[1])),
        }
        None
    }

    pub(super) fn expr(&mut self, node: usize, scope: &Scope, expected: Option<&str>) -> String {
        let mut work = vec![Work::Read(node)];
        let mut stack: Vec<usize> = vec![];
        let mut terms: Vec<Term> = vec![];
        let mut bindings = scope.clone();
        let mut introductions = Vec::new();
        while let Some(task) = work.pop() {
            let mut quantifier = None;
            let mut state = "resolved";
            let mut binder = None;
            let (part, op, arity) = match task {
                Work::Read(part) => {
                    if let Some(row) = self.schedule(part, &mut work, &mut bindings) {
                        introductions.push((terms.len(), row));
                    }
                    continue;
                }
                Work::Apply(part, op, arity) => (part, op, arity),
                Work::Close(part, op, key, domain, valid, outer) => {
                    quantifier = Some(domain);
                    binder = Some(key);
                    if !valid {
                        state = "invalid";
                    }
                    bindings = outer;
                    (part, op, 1)
                }
            };
            let origin = self.origin(part);
            let operands = stack.split_off(stack.len() - arity);
            let args: Vec<_> = operands.iter().map(|&a| &terms[a].row["id"]).collect();
            let mut row = json!({"kind":"expression", "origin":origin,
                "id":format!("expr:{origin}"), "op":op, "args":args});
            let numbers = operands.iter().all(|&a| terms[a].numeric);
            let numeric = matches!(op.as_str(), "number" | "+" | "-" | "*" | "^ 2") && numbers;
            let choices = match op.as_str() {
                "reference" => {
                    let name = self.words(part);
                    row["value"] = json!(name);
                    let binding = bindings.get(&name);
                    if let Some((key, _)) = binding {
                        row["ref"] = json!(key);
                    }
                    if let Some((_, Some(typ))) = binding {
                        vec![Choice::leaf(typ)]
                    } else {
                        state = "unknown";
                        TYPES.iter().map(|t| Choice::leaf(t)).collect()
                    }
                }
                "number" => {
                    row["value"] = json!(self.text(part));
                    vec![Choice::leaf("ℕ"), Choice::leaf("ℝ"), Choice::leaf("ℤ")]
                }
                "annotate" => {
                    let typ = self.words(self.children(part)[3]);
                    row["value"] = json!(typ);
                    if terms[operands[0]].outputs().contains(typ.as_str()) {
                        vec![Choice {
                            inputs: vec![typ.clone()],
                            output: typ,
                        }]
                    } else {
                        vec![]
                    }
                }
                "∀" | "∃" => {
                    row["binder"] = json!(binder);
                    if terms[operands[0]].outputs().contains("Prop") {
                        vec![Choice {
                            inputs: vec!["Prop".into()],
                            output: "Prop".into(),
                        }]
                    } else {
                        vec![]
                    }
                }
                _ => {
                    let mut default = None;
                    if numbers && matches!(op.as_str(), "=" | "<" | "≤") {
                        for (key, typ) in bindings.values() {
                            if let Some(t) = typ
                                .as_deref()
                                .filter(|t| scalar(t) && !key.starts_with("declaration:"))
                            {
                                if default.is_some_and(|previous| previous != t) {
                                    default = None;
                                    break;
                                }
                                default = Some(t);
                            }
                        }
                    }
                    combinations(&op, &operands, &terms, default)
                }
            };
            stack.push(terms.len());
            terms.push(Term {
                row,
                operands,
                choices,
                required: None,
                numeric,
                quantifier,
                state,
            });
        }

        let required = expected.or_else(|| formula(self.kind(node)).then_some("Prop"));
        constrain(&mut terms, stack[0], required);
        let mut binders = introductions.into_iter().peekable();
        let mut key = String::new();
        for (i, term) in terms.into_iter().enumerate() {
            while let Some((_, binder)) = binders.next_if(|(at, _)| *at == i) {
                self.add(binder);
            }
            let row = term.row;
            key = self.add(row.clone());
            if let Some(args) = row["args"].as_array() {
                for id in args {
                    self.edge(&key, "operand", id.as_str().unwrap());
                }
            }
            for (field, role) in [("binder", "binds"), ("ref", "refers")] {
                if let Some(id) = row[field].as_str() {
                    self.edge(&key, role, id);
                }
            }
            if let Some(sig) = row["signature"].as_array() {
                let parts: Vec<_> = sig.iter().map(|v| v.as_str().unwrap().to_owned()).collect();
                self.structure(&key, &parts);
            }
        }
        key
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::resolve;

    #[test]
    fn only_catalogued_structures_are_applicable() {
        let operators = [
            "⊥", "¬", "∧", "∨", "→", "↔", "∀", "∃", "↑", "^ 2", "+", "*", "=", "<", "≤", "∈", "⊆",
            "∪", "∩", "apply", "∘",
        ];
        let count = |ops: &[&str], types: &[&str]| {
            let mut n = 0;
            for op in ops {
                n += usize::from(signature(op, &[]).is_some());
                for a in types {
                    n += usize::from(signature(op, &[a]).is_some());
                    for b in types {
                        n += usize::from(signature(op, &[a, b]).is_some());
                    }
                }
            }
            n
        };
        let base: Vec<_> = TYPES.into_iter().filter(|t| !t.contains('ℤ')).collect();
        assert_eq!(count(&operators, &base), 51);
        let mut preview = operators.to_vec();
        preview.extend(["abs", "max", "-", "/", "neg", "↑ℤ"]);
        // The four real operations, natural subtraction and the ℕ input of ↑ℤ.
        assert_eq!(count(&preview, &base), 57);
        assert_eq!(count(&preview, &TYPES), 102);
        assert_eq!(
            signature("apply", &["ℕ → Prop", "ℕ"]).as_deref(),
            Some("Prop")
        );
        assert_eq!(
            signature("∘", &["ℕ → ℝ", "ℝ → ℕ"]).as_deref(),
            Some("ℝ → ℝ")
        );
        for (op, args) in [
            ("∈", ["ℕ", "Set ℝ"]),
            ("+", ["ℕ", "ℝ"]),
            ("apply", ["Set ℝ", "ℝ"]),
            ("∘", ["ℕ → ℝ", "ℕ → ℝ"]),
            ("=", ["Prop", "Prop"]),
        ] {
            assert!(signature(op, &args).is_none());
        }
        assert!(signature("↑", &["ℝ"]).is_none());
    }

    #[test]
    fn quantifier_uses_the_exact_bound_operand_and_cast() {
        let source = "conjecture image\nshow ∀ n : ℕ, (↑n : ℝ) + 1 = 2\nend";
        let report = resolve(source, "Main").unwrap();
        let nodes = report["mir"]["nodes"].as_array().unwrap();
        let find = |op: &str| nodes.iter().find(|n| n["op"] == op).unwrap();
        let binder = nodes.iter().find(|n| n["role"] == "quantifier").unwrap();
        assert_eq!(find("∀")["binder"], binder["id"]);
        assert_eq!(find("reference")["ref"], binder["id"]);
        assert_eq!(find("↑")["args"][0], find("reference")["id"]);
        assert_eq!(find("↑")["signature"], json!(["↑", "ℕ", "ℝ"]));
        assert_eq!(find("+")["signature"], json!(["+", "ℝ", "ℝ", "ℝ"]));
        assert_eq!(find("∀")["status"], "resolved");
        assert!(nodes
            .iter()
            .filter(|n| n["op"] == "number")
            .all(|n| n["expected"] == "ℝ"));
    }

    #[test]
    fn unknown_capture_ambiguity_and_type_mismatch_are_distinct() {
        for (formula, op, expected) in [
            ("∀ n : ℕ, ∃ n : ℕ, n = n", "∀", "invalid"),
            ("0 < 1", "<", "ambiguous"),
            ("(1 : ℕ) = (1 : ℝ)", "=", "invalid"),
            ("∀ x : ℝ, (↑x : ℝ) = x", "↑", "invalid"),
            ("x = (1 : ℕ)", "=", "unknown"),
        ] {
            let source = format!("conjecture probe\nshow {formula}\nend");
            let report = resolve(&source, "Main").unwrap();
            let row = report["mir"]["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .find(|n| n["op"] == op)
                .unwrap();
            assert_eq!(row["status"], expected, "{formula}");
            assert!(row["type"].is_null());
            assert!(row.get("signature").is_none());
            if expected == "ambiguous" {
                assert_eq!(row["candidates"], json!(["ℕ", "ℝ", "ℤ"]));
            }
        }
    }
}
