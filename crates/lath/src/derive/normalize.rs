//! Normalize both sides of a typed equality, carrying a Lean proof of each
//! rewrite. Equal normal forms are useful only with both derivations intact.

use super::{congruent, Attempt, Engine, Proof, LIMIT, SHAPE};
use serde_json::{json, Value};
use std::collections::HashSet;

const MAX_STEPS: usize = 128;
// Signed expansions distribute negation as well as multiplication. Keep
// the earlier work and rendering limits on the original semiring fragment.
const RING_STEPS: usize = 512;
const RING_CHARS: usize = 24_576;
const MAX_NODES: usize = 511;
const MAX_CHARS: usize = 4096;
const MAX_DEPTH: usize = 64;

type Result<T> = std::result::Result<T, &'static str>;

fn binary(op: &str, a: &Value, b: &Value) -> Value {
    Value::Array(vec![json!(op), a[1].clone(), a.clone(), b.clone()])
}

fn neg(term: &Value) -> Value {
    json!(["neg", term[1], term])
}

fn signed(term: &Value) -> bool {
    match term[0].as_str() {
        Some("-" | "neg") => true,
        Some("+" | "*") => signed(&term[2]) || signed(&term[3]),
        Some("^ 2") => signed(&term[2]),
        _ => false,
    }
}

fn coefficient(term: &Value) -> bool {
    match term[0].as_str() {
        Some("number") => !matches!(term[2].as_str(), Some("0" | "1")),
        Some("+" | "*") => coefficient(&term[2]) || coefficient(&term[3]),
        Some("neg") => coefficient(&term[2]),
        _ => false,
    }
}

fn equality(a: &Value, b: &Value) -> Value {
    Value::Array(vec![json!("="), json!("Prop"), a.clone(), b.clone()])
}

fn numeral(value: &Value, digits: &str) -> bool {
    value[0] == "number" && value[2] == digits
}

// Every rewrite and congruence step has a single scalar domain. A variable,
// application or explicit cast determines it for the other operands. A purely
// numeric subproof must retain its own domain, even inside a larger proof.
fn determines_domain(term: &Value) -> bool {
    match term[0].as_str() {
        Some("reference" | "apply" | "↑") => true,
        Some("+" | "*") => determines_domain(&term[2]) || determines_domain(&term[3]),
        Some("^ 2") => determines_domain(&term[2]),
        _ => false,
    }
}

// A missing internal proof means the subtree has not changed. A failed
// inference must never be interpreted as an unchanged subtree.
fn endpoint<'a>(original: &'a Value, proof: &'a Option<Proof>) -> &'a Value {
    proof.as_ref().map_or(original, |p| &p.goal[3])
}

pub(super) fn comparison(engine: &Engine<'_>, g: &Value, op: &str) -> Result<String> {
    let inferred = determines_domain(&g[2]) || determines_domain(&g[3]);
    let domain = &g[2][1];
    let left = render(engine, &g[2], domain, inferred, 0)?;
    let right = render(engine, &g[3], domain, inferred, 0)?;
    Ok(format!("{left} {op} {right}"))
}

fn render(
    engine: &Engine<'_>,
    term: &Value,
    domain: &Value,
    inferred: bool,
    minimum: u8,
) -> Result<String> {
    if term[1] != *domain || !matches!(domain.as_str(), Some("ℕ" | "ℝ" | "ℚ")) {
        return Err(SHAPE);
    }
    let (precedence, text) = match term[0].as_str() {
        Some(op @ ("+" | "*")) => {
            let precedence = if op == "+" { 1 } else { 2 };
            let a = render(engine, &term[2], domain, inferred, precedence)?;
            let b = render(engine, &term[3], domain, inferred, precedence + 1)?;
            (precedence, format!("{a} {op} {b}"))
        }
        Some("^ 2") => {
            let base = render(engine, &term[2], domain, inferred, 4)?;
            (3, format!("{base} ^ 2"))
        }
        Some("number") if inferred => {
            let digits = term[2]
                .as_str()
                .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
                .ok_or(SHAPE)?;
            return Ok(digits.to_owned());
        }
        _ => return engine.scalar(term),
    };
    Ok(if precedence < minimum {
        format!("({text})")
    } else {
        text
    })
}

struct Normalizer<'a, 'm> {
    engine: &'a mut Engine<'m>,
    steps: usize,
    depth: usize,
    ring: bool,
    expand_coefficients: bool,
    normal_forms: HashSet<Value>,
}

impl Normalizer<'_, '_> {
    // Check generated expressions as well as the input. In particular, one
    // square or distribution may duplicate a previously normalized subtree.
    fn check(&self, term: &Value) -> Result<()> {
        let mut stack = vec![(term, 1)];
        let mut count = 0;
        while let Some((node, depth)) = stack.pop() {
            count += if node[0] == "^ 2" { 2 } else { 1 };
            if depth > MAX_DEPTH || count > MAX_NODES {
                return Err(LIMIT);
            }
            if let Some(items) = node.as_array() {
                for child in items.iter().skip(2).filter(|item| item.is_array()) {
                    stack.push((child, depth + 1));
                }
            }
        }
        if self.engine.scalar(term)?.chars().count() > MAX_CHARS {
            return Err(LIMIT);
        }
        Ok(())
    }

    fn record(&mut self, candidate: Attempt) -> Attempt {
        let proof = candidate?.ok_or(SHAPE)?;
        self.steps += 1;
        let (steps, chars) = if self.ring {
            (RING_STEPS, RING_CHARS)
        } else {
            (MAX_STEPS, MAX_CHARS)
        };
        if self.steps > steps || proof.term.chars().count() > chars {
            return Err(LIMIT);
        }
        let mut depth = 0;
        for byte in proof.term.bytes() {
            match byte {
                b'(' => depth += 1,
                b')' => depth -= 1,
                _ => {}
            }
            if depth > MAX_DEPTH {
                return Err(LIMIT);
            }
        }
        Ok(Some(proof))
    }

    fn step(&mut self, goal: &Value, rule: &str, term: String, inputs: Vec<Proof>) -> Attempt {
        let proof = self.engine.step(goal, rule, term, inputs);
        self.record(proof)
    }

    // Match the reference argument grammar. Extra parentheses around nested
    // operations can change the elaborated Add/Mul instances. Preserve the
    // exact tree using precedence and left associativity instead.
    fn argument(&self, step: &Value, term: &Value) -> Result<String> {
        if self.ring {
            return self.engine.scalar(term);
        }
        render(self.engine, term, &step[1], determines_domain(step), 4)
    }

    fn law(&mut self, start: &Value, end: Value, name: &str, args: &[&Value]) -> Attempt {
        self.check(&end)?;
        let mut term = crate::target_mir::library(name);
        for arg in args {
            term.push(' ');
            term.push_str(&self.argument(start, arg)?);
        }
        self.step(&equality(start, &end), name, term, vec![])
    }

    fn chain(&mut self, left: Option<Proof>, right: Option<Proof>) -> Attempt {
        match (left, right) {
            (None, proof) | (proof, None) => Ok(proof),
            (Some(a), Some(b)) => {
                if a.goal[3] != b.goal[2] {
                    return Err(SHAPE);
                }
                self.step(
                    &equality(&a.goal[2], &b.goal[3]),
                    "Eq.trans",
                    format!("_root_.Eq.trans {} {}", a.arg(), b.arg()),
                    vec![a, b],
                )
            }
        }
    }

    fn lift(&mut self, term: &Value, left: Option<Proof>, right: Option<Proof>) -> Attempt {
        if left.is_none() && right.is_none() {
            return Ok(None);
        }
        let (op, function) = if term[0] == "+" {
            ("+", "_root_.Add.add")
        } else {
            ("*", "_root_.Mul.mul")
        };
        let end = binary(op, endpoint(&term[2], &left), endpoint(&term[3], &right));
        self.check(&end)?;
        let goal = equality(term, &end);
        match (left, right) {
            (Some(a), Some(b)) => {
                let proof = congruent(self.engine, &goal, a, b);
                self.record(proof)
            }
            (Some(a), None) => {
                let b = self.argument(term, &term[3])?;
                self.step(
                    &goal,
                    "congrFun",
                    format!(
                        "_root_.congrFun (_root_.congrArg {function} {}) {b}",
                        a.arg()
                    ),
                    vec![a],
                )
            }
            (None, Some(b)) => {
                let a = self.argument(term, &term[2])?;
                self.step(
                    &goal,
                    "congrArg",
                    format!("_root_.congrArg ({function} {a}) {}", b.arg()),
                    vec![b],
                )
            }
            (None, None) => Ok(None),
        }
    }

    // Expand a coefficient only when both ordered sums still differ.
    // Every numeral above two comes from the successor law on ℕ, with
    // addition in the requested ring. Never evaluate through a float.
    fn numeral(&mut self, term: &Value) -> Attempt {
        let n = term[2]
            .as_str()
            .ok_or(SHAPE)?
            .parse::<u8>()
            .map_err(|_| LIMIT)?;
        let (rule, proof) = match n {
            0 | 1 => return Ok(None),
            2 => (
                "one_add_one_eq_two",
                "_root_.Eq.symm _root_.one_add_one_eq_two".to_owned(),
            ),
            3..=16 => ("Nat.cast_succ", format!("_root_.Nat.cast_succ {}", n - 1)),
            _ => return Err(LIMIT),
        };
        let pred = json!(["number", term[1], (n - 1).to_string()]);
        let one = json!(["number", term[1], "1"]);
        let end = binary("+", &pred, &one);
        self.check(&end)?;
        self.step(&equality(term, &end), rule, proof, vec![])
    }

    fn negative(&mut self, term: &Value) -> Attempt {
        let Some(child) = self.normalize(&term[2])? else {
            return Ok(None);
        };
        let end = neg(&child.goal[3]);
        self.check(&end)?;
        self.step(
            &equality(term, &end),
            "congrArg",
            format!("_root_.congrArg _root_.Neg.neg {}", child.arg()),
            vec![child],
        )
    }

    // Sort products by their factors' written names, never by the incidental
    // order of binder IDs or the parentheses around a rendered Lean argument.
    fn key(&self, term: &Value) -> Result<String> {
        match term[0].as_str() {
            // Adjacent opposite monomials cancel by an explicit additive law.
            Some("neg") if self.ring => self.key(&term[2]),
            Some("*") => Ok(format!("{} * {}", self.key(&term[2])?, self.key(&term[3])?)),
            Some("number") => Ok(term[2].as_str().ok_or(SHAPE)?.to_owned()),
            Some("reference") => Ok(self
                .engine
                .scalar(term)?
                .trim_matches(['«', '»'])
                .to_owned()),
            _ => self.engine.scalar(term),
        }
    }

    // Children of a binary operator are already normalized. Each branch is a
    // typed instance of the named law, in the direction used by the proof.
    fn rewrite(&mut self, term: &Value) -> Attempt {
        let (a, b) = (&term[2], &term[3]);
        let (op, assoc, swap, comm) = match term[0].as_str() {
            Some("number") if self.expand_coefficients => return self.numeral(term),
            Some("-") if self.ring => {
                return self.law(term, binary("+", a, &neg(b)), "sub_eq_add_neg", &[a, b])
            }
            Some("neg") if self.ring => {
                if a[0] == "+" {
                    return self.law(
                        term,
                        binary("+", &neg(&a[2]), &neg(&a[3])),
                        "neg_add",
                        &[&a[2], &a[3]],
                    );
                }
                if a[0] == "neg" {
                    return self.law(term, a[2].clone(), "neg_neg", &[&a[2]]);
                }
                if numeral(a, "0") {
                    return self.law(term, a.clone(), "neg_zero", &[]);
                }
                return Ok(None);
            }
            Some("^ 2") => return self.law(term, binary("*", a, a), "pow_two", &[a]),
            Some("+") => ("+", "add_assoc", "add_left_comm", "add_comm"),
            Some("*") => ("*", "mul_assoc", "mul_left_comm", "mul_comm"),
            _ => return Ok(None),
        };
        if op == "+" {
            if numeral(a, "0") {
                return self.law(term, b.clone(), "zero_add", &[b]);
            }
            if numeral(b, "0") {
                return self.law(term, a.clone(), "add_zero", &[a]);
            }
            if self.ring {
                let first = if b[0] == "+" { &b[2] } else { b };
                let opposite = if a[0] == "neg" && a[2] == *first {
                    Some((first, "neg_add_cancel", "neg_add_cancel_left"))
                } else if first[0] == "neg" && first[2] == *a {
                    Some((a, "add_neg_cancel", "add_neg_cancel_left"))
                } else {
                    None
                };
                if let Some((atom, cancel, cancel_left)) = opposite {
                    return if b[0] == "+" {
                        self.law(term, b[3].clone(), cancel_left, &[atom, &b[3]])
                    } else {
                        self.law(term, json!(["number", a[1], "0"]), cancel, &[atom])
                    };
                }
            }
        } else {
            if numeral(a, "0") {
                return self.law(term, a.clone(), "zero_mul", &[b]);
            }
            if numeral(b, "0") {
                return self.law(term, b.clone(), "mul_zero", &[a]);
            }
            if numeral(a, "1") {
                return self.law(term, b.clone(), "one_mul", &[b]);
            }
            if numeral(b, "1") {
                return self.law(term, a.clone(), "mul_one", &[a]);
            }
            if self.ring && a[0] == "neg" {
                return self.law(term, neg(&binary("*", &a[2], b)), "neg_mul", &[&a[2], b]);
            }
            if self.ring && b[0] == "neg" {
                return self.law(term, neg(&binary("*", a, &b[2])), "mul_neg", &[a, &b[2]]);
            }
            if numeral(a, "2") {
                return self.law(term, binary("+", b, b), "two_mul", &[b]);
            }
            if numeral(b, "2") {
                return self.law(term, binary("+", a, a), "mul_two", &[a]);
            }
            if a[0] == "+" {
                let (x, y) = (&a[2], &a[3]);
                let end = binary("+", &binary("*", x, b), &binary("*", y, b));
                return self.law(term, end, "add_mul", &[x, y, b]);
            }
            if b[0] == "+" {
                let (x, y) = (&b[2], &b[3]);
                let end = binary("+", &binary("*", a, x), &binary("*", a, y));
                return self.law(term, end, "mul_add", &[a, x, y]);
            }
        }

        if a[0] == op {
            let (x, y) = (&a[2], &a[3]);
            return self.law(term, binary(op, x, &binary(op, y, b)), assoc, &[x, y, b]);
        }
        if b[0] == op {
            let (x, y) = (&b[2], &b[3]);
            if self.key(a)? > self.key(x)? {
                return self.law(term, binary(op, x, &binary(op, a, y)), swap, &[a, x, y]);
            }
        } else if self.key(a)? > self.key(b)? {
            return self.law(term, binary(op, b, a), comm, &[a, b]);
        }
        Ok(None)
    }

    // Only remember fixed points. A changed input still needs a fresh
    // proof, even if a previous subproof reached the same expression.
    fn normalize(&mut self, term: &Value) -> Attempt {
        if self.depth >= MAX_DEPTH {
            return Err(LIMIT);
        }
        if self.ring && self.normal_forms.contains(term) {
            return Ok(None);
        }
        self.depth += 1;
        let proof = self.expand(term);
        self.depth -= 1;
        if !self.ring {
            return proof;
        }
        let result = proof?;
        let end = endpoint(term, &result);
        if !self.normal_forms.contains(end) {
            self.engine.charge(end.to_string().len())?;
            self.normal_forms.insert(end.clone());
        }
        Ok(result)
    }

    fn expand(&mut self, term: &Value) -> Attempt {
        let prefix = match term[0].as_str() {
            Some("+" | "*") => {
                self.engine.spend()?;
                let left = self.normalize(&term[2])?;
                let right = self.normalize(&term[3])?;
                self.lift(term, left, right)?
            }
            Some("neg") if self.ring => {
                self.engine.spend()?;
                self.negative(term)?
            }
            Some("number") if self.expand_coefficients => None,
            Some("-") if self.ring => None,
            Some("^ 2") => None,
            _ => return Ok(None),
        };
        let Some(rewrite) = self.rewrite(endpoint(term, &prefix))? else {
            return Ok(prefix);
        };
        let rest = self.normalize(&rewrite.goal[3])?;
        let suffix = self.chain(Some(rewrite), rest)?;
        self.chain(prefix, suffix)
    }
}

pub(super) fn prove(engine: &mut Engine<'_>, goal: &Value) -> Attempt {
    engine.spend()?;
    let (left, right) = (&goal[2], &goal[3]);
    if goal[0] != "="
        || goal[1] != "Prop"
        || !matches!(left[1].as_str(), Some("ℕ" | "ℝ" | "ℚ"))
        || left[1] != right[1]
    {
        return Ok(None);
    }

    let mut derivation = Normalizer {
        engine,
        steps: 0,
        depth: 0,
        ring: false,
        expand_coefficients: false,
        normal_forms: HashSet::new(),
    };
    derivation.check(left)?;
    derivation.check(right)?;
    derivation.ring = left[1] == "ℚ" || (left[1] == "ℝ" && (signed(left) || signed(right)));
    if left == right {
        return derivation.step(goal, "rfl", "rfl".into(), vec![]);
    }
    let mut first = derivation.normalize(left)?;
    let mut second = derivation.normalize(right)?;
    let (a, b) = (endpoint(left, &first), endpoint(right, &second));
    if a != b && left[1] != "ℕ" && (coefficient(a) || coefficient(b)) {
        derivation.ring = true;
        derivation.expand_coefficients = true;
        derivation.normal_forms.clear();
        let (p, q) = (derivation.normalize(a)?, derivation.normalize(b)?);
        first = derivation.chain(first, p)?;
        second = derivation.chain(second, q)?;
    }
    if endpoint(left, &first) != endpoint(right, &second) {
        return Ok(None);
    }
    let Some(proof) = second else {
        return Ok(first);
    };
    let reverse = derivation.step(
        &equality(&proof.goal[3], right),
        "Eq.symm",
        format!("_root_.Eq.symm {}", proof.arg()),
        vec![proof],
    )?;
    derivation.chain(first, reverse)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{parse, Expr};

    // Public identities from tests/test_normalize.py. Only the tests use this
    // arithmetic parser. Production consumes the typed resolution directly.
    fn operand(input: &str, domain: &str) -> Value {
        fn typed(expr: &Expr, domain: &str) -> Value {
            match expr {
                Expr::Name { value } => json!(["reference", domain, value]),
                Expr::Number { value } => json!(["number", domain, value]),
                Expr::Add { args } | Expr::Mul { args } => {
                    let op = if matches!(expr, Expr::Add { .. }) {
                        "+"
                    } else {
                        "*"
                    };
                    binary(op, &typed(&args[0], domain), &typed(&args[1], domain))
                }
                Expr::Pow { args } => json!(["^ 2", domain, typed(&args[0], domain)]),
                _ => panic!("unexpected expression in the normalization controls"),
            }
        }
        typed(&parse(input).unwrap(), domain)
    }

    fn audit(proof: &Proof) -> usize {
        assert_eq!(proof.goal[0], "=");
        assert!(!proof.term.is_empty());
        assert!(proof.term.chars().count() <= MAX_CHARS);
        match (proof.rule.as_str(), proof.inputs.as_slice()) {
            ("Eq.trans", [a, b]) => {
                assert_eq!(proof.goal[2], a.goal[2]);
                assert_eq!(a.goal[3], b.goal[2]);
                assert_eq!(proof.goal[3], b.goal[3]);
            }
            ("Eq.symm", [a]) => {
                assert_eq!(proof.goal[2], a.goal[3]);
                assert_eq!(proof.goal[3], a.goal[2]);
            }
            ("congrFun", [a]) => {
                assert_eq!(proof.goal[2][3], proof.goal[3][3]);
                assert_eq!(a.goal, equality(&proof.goal[2][2], &proof.goal[3][2]));
            }
            ("congrArg", [b]) => {
                assert_eq!(proof.goal[2][2], proof.goal[3][2]);
                assert_eq!(b.goal, equality(&proof.goal[2][3], &proof.goal[3][3]));
            }
            ("congr", [a, b]) => {
                assert_eq!(a.goal, equality(&proof.goal[2][2], &proof.goal[3][2]));
                assert_eq!(b.goal, equality(&proof.goal[2][3], &proof.goal[3][3]));
            }
            ("Eq.trans" | "Eq.symm" | "congr" | "congrArg" | "congrFun", _) => {
                panic!("wrong inputs for {}", proof.rule)
            }
            ("rfl", []) => assert_eq!(proof.goal[2], proof.goal[3]),
            _ => assert!(proof.inputs.is_empty()),
        }
        for input in &proof.inputs {
            assert!(proof.term.contains(&input.term));
        }
        1 + proof.inputs.iter().map(audit).sum::<usize>()
    }

    #[test]
    fn public_equalities() {
        // The shorter author name sorts first, even if the IDs sort in
        // reverse and both names share a prefix inside Lean's guillemets.
        let mut engine = Engine::fixture(&["a", "b"], 512);
        engine.names.insert("a", "xy");
        engine.names.insert("b", "x");
        let goal = equality(&operand("b + a + 0", "ℝ"), &operand("a + b", "ℝ"));
        let pending = prove(&mut engine, &goal).unwrap().unwrap();
        assert_eq!(
            pending.term,
            "_root_.Eq.trans (_root_.add_zero («x» + «xy»)) (_root_.Eq.symm (_root_.add_comm «xy» «x»))"
        );
        for domain in ["ℝ", "ℕ"] {
            let mut engine = Engine::fixture(&["x", "y", "z"], 512);
            let renderer = Normalizer {
                engine: &mut engine,
                steps: 0,
                depth: 0,
                ring: false,
                expand_coefficients: false,
                normal_forms: HashSet::new(),
            };
            for (expression, expected) in [
                ("x * y + y * y", "(«x» * «y» + «y» * «y»)"),
                ("(x + 1) * (1 + y)", "((«x» + 1) * (1 + «y»))"),
                ("x + (y + z)", "(«x» + («y» + «z»))"),
                ("x * (y * z)", "(«x» * («y» * «z»))"),
                ("(x + 1) ^ 2", "((«x» + 1) ^ 2)"),
                ("(x ^ 2) ^ 2", "((«x» ^ 2) ^ 2)"),
            ] {
                let term = operand(expression, domain);
                assert_eq!(renderer.argument(&term, &term).unwrap(), expected);
            }
            // Even with a variable elsewhere in the proof, each standalone
            // numeric rewrite must be unambiguous in its own domain.
            for (left, right) in [("1 + 0", "1"), ("(1 + 0) + x", "1 + x")] {
                let goal = equality(&operand(left, domain), &operand(right, domain));
                let proof = prove(&mut engine, &goal).unwrap().unwrap();
                assert!(proof
                    .term
                    .contains(&format!("_root_.add_zero (1 : {domain})")));
            }
            let goal = equality(&operand("(1 + 1) + 0", domain), &operand("1 + 1", domain));
            let proof = prove(&mut engine, &goal).unwrap().unwrap();
            assert_eq!(
                proof.term,
                format!("_root_.add_zero ((1 : {domain}) + (1 : {domain}))")
            );

            for (left, right) in [
                ("x + (y + z)", "z + (x + y)"),
                ("x + y + z", "z + y + x"),
                ("x * y * z", "z * y * x"),
                ("x * (y + 0) + (z + 0)", "z + y * x"),
                ("x * y + z * x", "x * (y + z)"),
                ("(x + y) ^ 2", "x ^ 2 + (x * y + y * x) + y ^ 2"),
                ("(x + y) ^ 2", "x ^ 2 + 2 * x * y + y ^ 2"),
                ("x * 2 + y * 2", "2 * (y + x)"),
                ("x * (y + z)", "y * x + z * x"),
                ("x ^ 2 + y + z + x ^ 2", "x * x + x * x + (z + y)"),
                ("(x + 1) * (1 + y)", "y + 1 + x * y + x"),
                ("(1 + 0) + x", "x + 1"),
                ("(x * 0 + y) * (1 + 0)", "y"),
                ("(x + 1) * 0 + y", "0 + y"),
                ("x * (y + 0)", "y * x"),
                ("x", "x"),
            ] {
                let goal = equality(&operand(left, domain), &operand(right, domain));
                let run = || {
                    let mut engine = Engine::fixture(&["x", "y", "z"], 512);
                    let proof = prove(&mut engine, &goal)
                        .unwrap_or_else(|e| {
                            panic!("{left} = {right} over {domain} failed with {e}")
                        })
                        .unwrap_or_else(|| panic!("no proof for {left} = {right} over {domain}"));
                    assert_eq!(proof.goal, goal);
                    assert!(audit(&proof) <= MAX_STEPS);
                    // Regression controls for the public Core mismatches.
                    // Check arguments to both arithmetic lemmas and lifts.
                    match left {
                        "(x + y) ^ 2" => assert!(proof.term.contains(
                            "_root_.add_assoc («x» * «x») («x» * «y») («x» * «y» + «y» * «y»)"
                        )),
                        "x ^ 2 + y + z + x ^ 2" => assert!(proof
                            .term
                            .contains("_root_.congrArg (_root_.Add.add («x» * «x» + «x» * «x»))")),
                        "(x + 1) * (1 + y)" => {
                            assert!(proof
                                .term
                                .contains("_root_.add_assoc 1 («x» * «y» + «y») «x»"));
                            assert!(proof.term.contains("_root_.congrArg (_root_.Add.add 1)"));
                        }
                        _ => {}
                    }
                    (proof.term, engine.remaining)
                };
                assert_eq!(run(), run());
            }
        }
    }

    #[test]
    fn polynomial_terms_and_expansion_stay_bounded() {
        for domain in ["ℝ", "ℚ"] {
            let compile = |goal: &str| {
                let source=format!("lemma trial\nlet x, y ∈ {domain}\nshow {goal}\nproof\nby algebraic normalization\nend\n");
                crate::derive::compile(&source, "Rows", 512)
            };
            for goal in [
                "(x - y) * (x + y) = x ^ 2 - y ^ 2",
                "(x - y) ^ 2 = x ^ 2 - 2 * (x * y) + y ^ 2",
                "((x - y) - x) + y = 0",
                "3 * (x - y) + y = 3 * x - 2 * y",
                "x - (0 * y) = x",
            ] {
                let r = compile(goal);
                assert_eq!(r["state"], "pending", "{goal} {}", r["diagnostics"]);
            }
            for goal in [
                "(x - y) * (x + y) = y ^ 2 - x ^ 2",
                "(x - y) ^ 2 = x ^ 2 - (x * y) + y ^ 2",
                "x - y = 0",
            ] {
                let r = compile(goal);
                assert_eq!(r["diagnostics"][0]["code"], "derive.unresolved", "{goal}");
                assert!(r["emission"].is_null());
            }
            for goal in [
                "17 * x - y = 16 * x + (x - y)",
                "((((x - y) ^ 2) ^ 2) ^ 2) ^ 2 = 0",
            ] {
                let r = compile(goal);
                assert!(
                    matches!(
                        r["diagnostics"][0]["code"].as_str(),
                        Some("derive.limit" | "derive.exhausted")
                    ),
                    "{goal} {}",
                    r["diagnostics"]
                );
                assert!(r["emission"].is_null());
            }
        }
        let truncated=crate::derive::compile("lemma sub\nlet x, y ∈ ℕ\nshow (x - y) + y = x\nproof\nby algebraic normalization\nend\n","Rows",512);
        assert_eq!(truncated["state"], "incomplete");
        assert!(truncated["emission"].is_null());
    }

    #[test]
    fn rejects_nonidentities() {
        for domain in ["ℝ", "ℕ"] {
            for (op, left, right) in [
                ("≤", "x + y", "y + x"),
                ("=", "x + y", "x * y"),
                ("=", "x + y + x", "x + y"),
                ("=", "x * (y + z)", "x * y + z"),
            ] {
                let mut engine = Engine::fixture(&["x", "y", "z"], 512);
                let goal = json!([op, "Prop", operand(left, domain), operand(right, domain)]);
                assert!(prove(&mut engine, &goal).unwrap().is_none());
            }
        }
        let mut engine = Engine::fixture(&["x"], 512);
        let mixed = equality(&operand("x", "ℝ"), &operand("x", "ℕ"));
        assert!(prove(&mut engine, &mixed).unwrap().is_none());
    }

    #[test]
    fn limits_and_exhaustion() {
        let goal = equality(&operand("x + y + z", "ℝ"), &operand("z + x + y", "ℝ"));
        let mut engine = Engine::fixture(&["x", "y", "z"], 1);
        assert!(prove(&mut engine, &goal).is_err());
        assert_eq!(engine.remaining, 0);

        let x = operand("x", "ℝ");
        let large = operand(&["(x + y)"; 16].join(" * "), "ℝ");
        let mut engine = Engine::fixture(&["x", "y"], 4096);
        assert!(matches!(
            prove(&mut engine, &equality(&large, &x)),
            Err(LIMIT)
        ));
        assert!(4096 - engine.remaining < 512);

        let deep = (0..MAX_DEPTH).fold(x.clone(), |a, _| binary("+", &a, &x));
        let wide = (0..9).fold(x.clone(), |a, _| binary("+", &a, &a));
        let long = json!(["number", "ℝ", "1".repeat(MAX_CHARS + 1)]);
        for oversized in [deep, wide, long] {
            let mut engine = Engine::fixture(&["x"], 4096);
            assert!(matches!(
                prove(&mut engine, &equality(&oversized, &oversized)),
                Err(LIMIT)
            ));
        }
    }
}
