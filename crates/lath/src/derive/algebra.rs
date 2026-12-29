//! Directed arithmetic laws over one scalar domain. Bind operands only from the
//! conclusion. Each side condition then needs an independent, in-scope proof.

use super::{Attempt, Engine, SHAPE};
use serde_json::{json, Value};

#[derive(Clone, Copy)]
enum Pattern {
    Variable(usize),
    Number(&'static str),
    Add(&'static Pattern, &'static Pattern),
    Mul(&'static Pattern, &'static Pattern),
    Square(&'static Pattern),
}

use Pattern::*;

const A: Pattern = Variable(0);
const B: Pattern = Variable(1);
const C: Pattern = Variable(2);
const D: Pattern = Variable(3);
const ZERO: Pattern = Number("0");
const ONE: Pattern = Number("1");
const TWO: Pattern = Number("2");

struct Relation(&'static str, Pattern, Pattern);

// Method phrase, Lean constant, conclusion, explicit operands, ordered premises.
// Lean infers the remaining operands from the conclusion and the evidence.
struct Law(
    &'static str,
    &'static str,
    Relation,
    &'static [Pattern],
    &'static [Relation],
);

const LAWS: &[Law] = &[
    Law(
        "commutativity of addition",
        "add_comm",
        Relation("=", Add(&A, &B), Add(&B, &A)),
        &[A, B],
        &[],
    ),
    Law(
        "commutativity of multiplication",
        "mul_comm",
        Relation("=", Mul(&A, &B), Mul(&B, &A)),
        &[A, B],
        &[],
    ),
    Law(
        "associativity of addition",
        "add_assoc",
        Relation("=", Add(&Add(&A, &B), &C), Add(&A, &Add(&B, &C))),
        &[A, B, C],
        &[],
    ),
    Law(
        "associativity of multiplication",
        "mul_assoc",
        Relation("=", Mul(&Mul(&A, &B), &C), Mul(&A, &Mul(&B, &C))),
        &[A, B, C],
        &[],
    ),
    Law(
        "exchanging the first two summands",
        "add_left_comm",
        Relation("=", Add(&A, &Add(&B, &C)), Add(&B, &Add(&A, &C))),
        &[A, B, C],
        &[],
    ),
    Law(
        "exchanging the last two summands",
        "add_right_comm",
        Relation("=", Add(&Add(&A, &B), &C), Add(&Add(&A, &C), &B)),
        &[A, B, C],
        &[],
    ),
    Law(
        "exchanging the first two factors",
        "mul_left_comm",
        Relation("=", Mul(&A, &Mul(&B, &C)), Mul(&B, &Mul(&A, &C))),
        &[A, B, C],
        &[],
    ),
    Law(
        "exchanging the last two factors",
        "mul_right_comm",
        Relation("=", Mul(&Mul(&A, &B), &C), Mul(&Mul(&A, &C), &B)),
        &[A, B, C],
        &[],
    ),
    Law(
        "doubling",
        "two_mul",
        Relation("=", Mul(&TWO, &A), Add(&A, &A)),
        &[A],
        &[],
    ),
    Law(
        "doubling",
        "mul_two",
        Relation("=", Mul(&A, &TWO), Add(&A, &A)),
        &[A],
        &[],
    ),
    Law(
        "definition of a square",
        "pow_two",
        Relation("=", Square(&A), Mul(&A, &A)),
        &[A],
        &[],
    ),
    Law(
        "left distributivity",
        "mul_add",
        Relation("=", Mul(&A, &Add(&B, &C)), Add(&Mul(&A, &B), &Mul(&A, &C))),
        &[A, B, C],
        &[],
    ),
    Law(
        "right distributivity",
        "add_mul",
        Relation("=", Mul(&Add(&A, &B), &C), Add(&Mul(&A, &C), &Mul(&B, &C))),
        &[A, B, C],
        &[],
    ),
    Law(
        "additive identity",
        "add_zero",
        Relation("=", Add(&A, &ZERO), A),
        &[A],
        &[],
    ),
    Law(
        "additive identity",
        "zero_add",
        Relation("=", Add(&ZERO, &A), A),
        &[A],
        &[],
    ),
    Law(
        "multiplicative identity",
        "mul_one",
        Relation("=", Mul(&A, &ONE), A),
        &[A],
        &[],
    ),
    Law(
        "multiplicative identity",
        "one_mul",
        Relation("=", Mul(&ONE, &A), A),
        &[A],
        &[],
    ),
    Law(
        "multiplication by zero",
        "zero_mul",
        Relation("=", Mul(&ZERO, &A), ZERO),
        &[A],
        &[],
    ),
    Law(
        "multiplication by zero",
        "mul_zero",
        Relation("=", Mul(&A, &ZERO), ZERO),
        &[A],
        &[],
    ),
    Law(
        "positivity of one",
        "zero_lt_one",
        Relation("<", ZERO, ONE),
        &[],
        &[],
    ),
    Law(
        "nonnegativity of one",
        "zero_le_one",
        Relation("≤", ZERO, ONE),
        &[],
        &[],
    ),
    Law(
        "nonnegativity of squares",
        "sq_nonneg",
        Relation("≤", ZERO, Square(&A)),
        &[A],
        &[],
    ),
    Law(
        "nonnegativity of squares",
        "mul_self_nonneg",
        Relation("≤", ZERO, Mul(&A, &A)),
        &[A],
        &[],
    ),
    Law(
        "adding a positive quantity",
        "lt_add_of_pos_right",
        Relation("<", A, Add(&A, &B)),
        &[A],
        &[Relation("<", ZERO, B)],
    ),
    Law(
        "adding a positive quantity",
        "lt_add_of_pos_left",
        Relation("<", A, Add(&B, &A)),
        &[A],
        &[Relation("<", ZERO, B)],
    ),
    Law(
        "adding a nonnegative quantity",
        "le_add_of_nonneg_right",
        Relation("≤", A, Add(&A, &B)),
        &[],
        &[Relation("≤", ZERO, B)],
    ),
    Law(
        "adding a nonnegative quantity",
        "le_add_of_nonneg_left",
        Relation("≤", A, Add(&B, &A)),
        &[],
        &[Relation("≤", ZERO, B)],
    ),
    Law(
        "monotonicity of addition",
        "add_le_add",
        Relation("≤", Add(&A, &C), Add(&B, &D)),
        &[],
        &[Relation("≤", A, B), Relation("≤", C, D)],
    ),
    Law(
        "strict monotonicity of addition",
        "add_lt_add",
        Relation("<", Add(&A, &C), Add(&B, &D)),
        &[],
        &[Relation("<", A, B), Relation("<", C, D)],
    ),
    Law(
        "strict monotonicity of addition",
        "add_lt_add_of_le_of_lt",
        Relation("<", Add(&A, &C), Add(&B, &D)),
        &[],
        &[Relation("≤", A, B), Relation("<", C, D)],
    ),
    Law(
        "strict monotonicity of addition",
        "add_lt_add_of_lt_of_le",
        Relation("<", Add(&A, &C), Add(&B, &D)),
        &[],
        &[Relation("<", A, B), Relation("≤", C, D)],
    ),
    Law(
        "multiplication by a nonnegative quantity",
        "mul_le_mul_of_nonneg_left",
        Relation("≤", Mul(&A, &B), Mul(&A, &C)),
        &[],
        &[Relation("≤", B, C), Relation("≤", ZERO, A)],
    ),
    Law(
        "multiplication by a nonnegative quantity",
        "mul_le_mul_of_nonneg_right",
        Relation("≤", Mul(&B, &A), Mul(&C, &A)),
        &[],
        &[Relation("≤", B, C), Relation("≤", ZERO, A)],
    ),
    Law(
        "multiplication by a positive quantity",
        "mul_lt_mul_of_pos_left",
        Relation("<", Mul(&A, &B), Mul(&A, &C)),
        &[],
        &[Relation("<", B, C), Relation("<", ZERO, A)],
    ),
    Law(
        "multiplication by a positive quantity",
        "mul_lt_mul_of_pos_right",
        Relation("<", Mul(&B, &A), Mul(&C, &A)),
        &[],
        &[Relation("<", B, C), Relation("<", ZERO, A)],
    ),
    Law(
        "positivity of a sum",
        "add_pos",
        Relation("<", ZERO, Add(&A, &B)),
        &[],
        &[Relation("<", ZERO, A), Relation("<", ZERO, B)],
    ),
    Law(
        "nonnegativity of a sum",
        "add_nonneg",
        Relation("≤", ZERO, Add(&A, &B)),
        &[],
        &[Relation("≤", ZERO, A), Relation("≤", ZERO, B)],
    ),
    Law(
        "positivity of a product",
        "mul_pos",
        Relation("<", ZERO, Mul(&A, &B)),
        &[],
        &[Relation("<", ZERO, A), Relation("<", ZERO, B)],
    ),
    Law(
        "nonnegativity of a product",
        "mul_nonneg",
        Relation("≤", ZERO, Mul(&A, &B)),
        &[],
        &[Relation("≤", ZERO, A), Relation("≤", ZERO, B)],
    ),
];

// These real order methods are explicit choices. Keep the original
// automatic search order and the cost of unrelated open goals stable.
const SIGNED: &[Law] = &[
    Law(
        "multiplication by a nonpositive quantity",
        "mul_le_mul_of_nonpos_left",
        Relation("≤", Mul(&A, &B), Mul(&A, &C)),
        &[],
        &[Relation("≤", C, B), Relation("≤", A, ZERO)],
    ),
    Law(
        "multiplication by a nonpositive quantity",
        "mul_le_mul_of_nonpos_right",
        Relation("≤", Mul(&B, &A), Mul(&C, &A)),
        &[],
        &[Relation("≤", C, B), Relation("≤", A, ZERO)],
    ),
    Law(
        "multiplication by a negative quantity",
        "mul_lt_mul_of_neg_left",
        Relation("<", Mul(&A, &B), Mul(&A, &C)),
        &[],
        &[Relation("<", C, B), Relation("<", A, ZERO)],
    ),
    Law(
        "multiplication by a negative quantity",
        "mul_lt_mul_of_neg_right",
        Relation("<", Mul(&B, &A), Mul(&C, &A)),
        &[],
        &[Relation("<", C, B), Relation("<", A, ZERO)],
    ),
    Law(
        "multiplication of inequalities",
        "mul_le_mul",
        Relation("≤", Mul(&A, &C), Mul(&B, &D)),
        &[],
        &[
            Relation("≤", A, B),
            Relation("≤", C, D),
            Relation("≤", ZERO, C),
            Relation("≤", ZERO, B),
        ],
    ),
    Law(
        "multiplication of inequalities",
        "mul_lt_mul",
        Relation("<", Mul(&A, &C), Mul(&B, &D)),
        &[],
        &[
            Relation("<", A, B),
            Relation("≤", C, D),
            Relation("<", ZERO, C),
            Relation("≤", ZERO, B),
        ],
    ),
    Law(
        "multiplication of inequalities",
        "mul_lt_mul_of_pos_of_nonneg",
        Relation("<", Mul(&A, &C), Mul(&B, &D)),
        &[],
        &[
            Relation("≤", A, B),
            Relation("<", C, D),
            Relation("<", ZERO, A),
            Relation("≤", ZERO, D),
        ],
    ),
];

struct Bindings<'a> {
    domain: &'a str,
    terms: [Option<&'a Value>; 4],
}

impl<'a> Bindings<'a> {
    fn matches(&mut self, pattern: Pattern, value: &'a Value) -> bool {
        let Some(items) = value.as_array() else {
            return false;
        };
        if value[1] != self.domain {
            return false;
        }
        match pattern {
            // A variable can denote a compound operand. Repetitions must have
            // the same resolved structure, including binder IDs and casts.
            Variable(i) => *self.terms[i].get_or_insert(value) == value,
            Number(n) => items.len() == 3 && value[0] == "number" && value[2] == n,
            Add(a, b) | Mul(a, b) => {
                let head = if matches!(pattern, Add(..)) { "+" } else { "*" };
                items.len() == 4
                    && value[0] == head
                    && self.matches(*a, &value[2])
                    && self.matches(*b, &value[3])
            }
            Square(a) => items.len() == 3 && value[0] == "^ 2" && self.matches(*a, &value[2]),
        }
    }

    // Explicit arguments and side conditions contain only bound operands and
    // constants. Never introduce a fresh unknown to satisfy a premise.
    fn operand(&self, pattern: Pattern) -> Result<Value, &'static str> {
        match pattern {
            Variable(i) => self.terms[i].cloned().ok_or(SHAPE),
            Number(n) => Ok(json!(["number", self.domain, n])),
            _ => Err(SHAPE),
        }
    }
}

// Simplification is strictly decreasing. Only laws with an immediate
// operand as their right side and no side conditions are eligible here.
pub(super) fn remove_identity(term: &Value) -> Option<(&'static str, &'static str, &Value)> {
    for Law(method, rule, Relation(op, lhs, rhs), args, needs) in LAWS {
        let Variable(index) = rhs else { continue };
        if !matches!(*rule, "zero_add" | "add_zero" | "one_mul" | "mul_one")
            || *op != "="
            || !needs.is_empty()
            || args.len() != 1
        {
            continue;
        }
        let mut bindings = Bindings {
            domain: term[1].as_str()?,
            terms: [None; 4],
        };
        if bindings.matches(*lhs, term) {
            return Some((method, rule, bindings.terms[*index]?));
        }
    }
    None
}

pub(super) fn phrase(head: &str) -> Option<&'static str> {
    LAWS.iter()
        .chain(SIGNED)
        .find(|law| law.1 == head)
        .map(|law| law.0)
}

pub(crate) fn identity(head: &str) -> bool {
    matches!(
        head,
        "sub_eq_add_neg"
            | "neg_add"
            | "neg_neg"
            | "neg_zero"
            | "neg_mul"
            | "mul_neg"
            | "add_neg_cancel"
            | "neg_add_cancel"
            | "add_neg_cancel_left"
            | "neg_add_cancel_left"
            | "one_add_one_eq_two"
            | "Nat.cast_succ"
    ) || LAWS
        .iter()
        .any(|Law(_, name, Relation(op, _, _), _, _)| *name == head && *op == "=")
}

fn embedding(engine: &mut Engine<'_>, phrase: &str, goal: &Value) -> Attempt {
    let (method, rule) = match (goal[2][1].as_str(), goal[0].as_str()) {
        (Some("ℝ"), Some("<")) => (
            "order preservation under the natural embedding",
            "Nat.cast_lt.mpr",
        ),
        (Some("ℝ"), Some("≤")) => (
            "order preservation under the natural embedding",
            "Nat.cast_le.mpr",
        ),
        (Some("ℝ"), Some("=")) => (
            "equality preservation under the natural embedding",
            "Nat.cast_inj.mpr",
        ),
        (Some("ℕ"), Some("<")) => (
            "order reflection under the natural embedding",
            "Nat.cast_lt.mp",
        ),
        (Some("ℕ"), Some("≤")) => (
            "order reflection under the natural embedding",
            "Nat.cast_le.mp",
        ),
        (Some("ℕ"), Some("=")) => ("injectivity of the natural embedding", "Nat.cast_inj.mp"),
        _ => return Ok(None),
    };
    if !phrase.is_empty() && phrase != method {
        return Ok(None);
    }
    engine.spend()?;
    let left = &goal[2];
    let right = &goal[3];
    let premise = if left[1] == "ℝ" {
        if ![left, right]
            .iter()
            .all(|v| v[0] == "↑" && v.as_array().is_some_and(|a| a.len() == 3) && v[2][1] == "ℕ")
        {
            return Ok(None);
        }
        json!([goal[0], "Prop", left[2], right[2]])
    } else {
        json!([goal[0], "Prop", ["↑", "ℝ", left], ["↑", "ℝ", right]])
    };
    // A cast must cite the corresponding local comparison. In particular,
    // reflection cannot be discharged by preserving the very goal under study.
    let Some(input) = engine.fact(&premise)? else {
        if !phrase.is_empty() {
            engine.blocked(&premise);
        }
        return Ok(None);
    };
    if !engine.accepts(std::slice::from_ref(&input)) {
        return Ok(None);
    }
    let term = format!("_root_.{rule} {}", input.arg());
    engine.step(goal, rule, term, vec![input])
}

// When the factor may vanish, only the weak conclusion survives. Retain
// an actual weakening step if the local evidence is a strict comparison.
fn weak_product_input(engine: &mut Engine<'_>, goal: &Value) -> Attempt {
    if let Some(p) = engine.fact(goal)? {
        return Ok(Some(p));
    }
    let strict = json!(["<", "Prop", goal[2], goal[3]]);
    if let Some(p) = engine.fact(&strict)? {
        return engine.step(
            goal,
            "le_of_lt",
            format!("_root_.le_of_lt {}", p.arg()),
            vec![p],
        );
    }
    engine.premise(goal)
}

pub(super) fn prove(engine: &mut Engine<'_>, phrase: &str, goal: &Value) -> Attempt {
    let Some([op, prop, left, right]) = goal.as_array().map(Vec::as_slice) else {
        return Ok(None);
    };
    let Some(domain @ ("ℕ" | "ℝ")) = left[1].as_str() else {
        return Ok(None);
    };
    if prop != "Prop" || right[1] != domain || !matches!(op.as_str(), Some("=" | "<" | "≤")) {
        return Ok(None);
    }

    let extra = if domain == "ℝ" && !phrase.is_empty() {
        SIGNED
    } else {
        &[]
    };
    let mut matched = 0;
    'law: for Law(method, rule, Relation(relation, a, b), args, needs) in LAWS.iter().chain(extra) {
        if (!phrase.is_empty() && phrase != *method) || op != *relation {
            continue;
        }
        engine.spend()?;
        let mut bindings = Bindings {
            domain,
            terms: [None; 4],
        };
        if !bindings.matches(*a, left) || !bindings.matches(*b, right) {
            continue;
        }
        let mut term = crate::target_mir::library(rule);
        for arg in *args {
            term.push(' ');
            term.push_str(&engine.scalar(&bindings.operand(*arg)?)?);
        }
        let mut inputs = Vec::new();
        for Relation(cmp, x, y) in *needs {
            let premise = json!([cmp, "Prop", bindings.operand(*x)?, bindings.operand(*y)?]);
            let input = if *cmp == "≤" && phrase.starts_with("multiplication ") {
                weak_product_input(engine, &premise)?
            } else {
                engine.premise(&premise)?
            };
            let Some(input) = input else {
                // Prefer a missing sign after both comparisons matched to
                // an earlier alternative that failed at its first input.
                if engine.active.len() == 1
                    && matches!(
                        phrase,
                        "multiplication of inequalities" | "strict monotonicity of addition"
                    )
                    && inputs.len() > matched
                {
                    engine.blocked_on = Some(premise);
                    matched = inputs.len();
                }
                continue 'law;
            };
            term.push(' ');
            term.push_str(&input.arg());
            inputs.push(input);
        }
        // A different law for the same goal may use the stated premise.
        if !engine.accepts(&inputs) {
            continue 'law;
        }
        return engine.step(goal, rule, term, inputs);
    }
    embedding(engine, phrase, goal)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> Engine<'static> {
        Engine::fixture(&["x", "y", "z", "w"], 512)
    }

    fn terms(domain: &str) -> [Value; 4] {
        ["x", "y", "z", "w"].map(|id| json!(["reference", domain, id]))
    }

    fn binary(op: &str, left: &Value, right: &Value) -> Value {
        let domain = if matches!(op, "+" | "*") {
            left[1].as_str().unwrap()
        } else {
            "Prop"
        };
        json!([op, domain, left, right])
    }

    #[test]
    fn identities_respect_direction_and_domain() {
        for domain in ["ℕ", "ℝ"] {
            let [x, y, z, _] = terms(domain);
            let zero = json!(["number", domain, "0"]);
            let one = json!(["number", domain, "1"]);
            let two = json!(["number", domain, "2"]);
            let sum = binary("+", &x, &y);
            for (method, lhs, rhs, rule) in [
                ("additive identity", binary("+", &zero, &x), &x, "zero_add"),
                (
                    "multiplicative identity",
                    binary("*", &one, &x),
                    &x,
                    "one_mul",
                ),
                (
                    "multiplication by zero",
                    binary("*", &zero, &x),
                    &zero,
                    "zero_mul",
                ),
                (
                    "doubling",
                    binary("*", &x, &two),
                    &binary("+", &x, &x),
                    "mul_two",
                ),
                (
                    "definition of a square",
                    json!(["^ 2", domain, sum]),
                    &binary("*", &sum, &sum),
                    "pow_two",
                ),
                (
                    "left distributivity",
                    binary("*", &z, &sum),
                    &binary("+", &binary("*", &z, &x), &binary("*", &z, &y)),
                    "mul_add",
                ),
            ] {
                let goal = binary("=", &lhs, rhs);
                let mut engine = fixture();
                let proof = prove(&mut engine, method, &goal).unwrap().unwrap();
                assert_eq!(proof.rule, rule);
                assert_eq!(proof.goal, goal);
                assert!(proof.inputs.is_empty());
                assert!(prove(&mut engine, method, &binary("=", rhs, &lhs))
                    .unwrap()
                    .is_none());
            }
            let wrong = binary("=", &json!(["^ 2", domain, x]), &binary("*", &x, &y));
            assert!(prove(&mut fixture(), "", &wrong).unwrap().is_none());
            let mixed = json!(["number", if domain == "ℕ" { "ℝ" } else { "ℕ" }, "0"]);
            let mixed = binary("=", &binary("+", &x, &mixed), &x);
            assert!(prove(&mut fixture(), "additive identity", &mixed)
                .unwrap()
                .is_none());
            let product = binary("≤", &zero, &binary("*", &x, &x));
            let square = prove(&mut fixture(), "nonnegativity of squares", &product)
                .unwrap()
                .unwrap();
            assert_eq!(square.term, "_root_.mul_self_nonneg «x»");
        }
    }

    #[test]
    fn strict_addition_requires_a_strict_link() {
        let [x, y, z, w] = terms("ℝ");
        let goal = binary("<", &binary("+", &x, &z), &binary("+", &y, &w));
        let method = "strict monotonicity of addition";
        for (first, second, rule) in [
            ("<", "<", "add_lt_add"),
            ("≤", "<", "add_lt_add_of_le_of_lt"),
            ("<", "≤", "add_lt_add_of_lt_of_le"),
            ("≤", "≤", ""),
        ] {
            let mut engine = fixture();
            engine.assume("right", binary(second, &z, &w));
            engine.assume("left", binary(first, &x, &y));
            let result = prove(&mut engine, method, &goal).unwrap();
            if rule.is_empty() {
                assert!(result.is_none());
            } else {
                let proof = result.unwrap();
                assert_eq!(proof.rule, rule);
                assert_eq!(proof.term, format!("_root_.{rule} «left» «right»"));
                assert_eq!(proof.inputs[0].goal, binary(first, &x, &y));
                assert_eq!(proof.inputs[1].goal, binary(second, &z, &w));
            }
        }
    }

    #[test]
    fn scaling_checks_factor_sign_and_premise_order() {
        let [x, y, z, w] = terms("ℝ");
        let zero = json!(["number", "ℝ", "0"]);
        for (method, op, rule) in [
            (
                "multiplication by a nonnegative quantity",
                "≤",
                "mul_le_mul_of_nonneg",
            ),
            (
                "multiplication by a positive quantity",
                "<",
                "mul_lt_mul_of_pos",
            ),
        ] {
            for side in ["left", "right"] {
                let scale = |v: &Value| {
                    if side == "left" {
                        binary("*", &x, v)
                    } else {
                        binary("*", v, &x)
                    }
                };
                let goal = binary(op, &scale(&y), &scale(&z));
                let mut reversed = fixture();
                reversed.assume("sign", binary(op, &zero, &x));
                reversed.assume("backwards", binary(op, &z, &y));
                assert!(prove(&mut reversed, method, &goal).unwrap().is_none());
                let mut engine = fixture();
                engine.assume("differentFactor", binary(op, &zero, &w));
                engine.assume("otherSign", binary(op, &x, &zero));
                engine.assume("order", binary(op, &y, &z));
                if op == "<" {
                    engine.assume("weak", binary("≤", &zero, &x));
                }
                assert!(prove(&mut engine, method, &goal).unwrap().is_none());
                engine.assume("sign", binary(op, &zero, &x));
                let proof = prove(&mut engine, method, &goal).unwrap().unwrap();
                assert_eq!(proof.term, format!("_root_.{rule}_{side} «order» «sign»"));
                assert_eq!(proof.inputs[0].goal, binary(op, &y, &z));
                assert_eq!(proof.inputs[1].goal, binary(op, &zero, &x));
                let different = binary(op, &scale(&y), &binary("*", &w, &z));
                assert!(prove(&mut engine, method, &different).unwrap().is_none());
            }
        }
    }

    #[test]
    fn embeddings_require_both_images_and_the_exact_fact() {
        let [x, y, _, _] = terms("ℕ");
        let one = json!(["number", "ℕ", "1"]);
        let sum = binary("+", &x, &one);
        let image = |v: &Value| json!(["↑", "ℝ", v]);
        for (op, head) in [
            ("<", "Nat.cast_lt"),
            ("≤", "Nat.cast_le"),
            ("=", "Nat.cast_inj"),
        ] {
            let lift = if op == "=" {
                "equality preservation under the natural embedding"
            } else {
                "order preservation under the natural embedding"
            };
            let reflect = if op == "=" {
                "injectivity of the natural embedding"
            } else {
                "order reflection under the natural embedding"
            };
            let natural = binary(op, &sum, &y);
            let real = binary(op, &image(&sum), &image(&y));
            let partial = binary(op, &binary("+", &image(&x), &image(&one)), &image(&y));
            let mut engine = fixture();
            engine.assume("wrong", binary(op, &y, &sum));
            engine.assume("partial", partial.clone());
            assert!(prove(&mut engine, lift, &real).unwrap().is_none());
            assert!(prove(&mut engine, reflect, &natural).unwrap().is_none());
            engine.assume("natural", natural.clone());
            assert!(prove(&mut engine, lift, &partial).unwrap().is_none());
            let one_cast = binary(op, &image(&sum), &y);
            assert!(prove(&mut engine, lift, &one_cast).unwrap().is_none());
            assert!(prove(&mut engine, reflect, &real).unwrap().is_none());
            let proof = prove(&mut engine, lift, &real).unwrap().unwrap();
            assert_eq!(proof.term, format!("_root_.{head}.mpr «natural»"));
            assert_eq!(proof.inputs[0].goal, natural);
            engine.assume("real", real.clone());
            let proof = prove(&mut engine, reflect, &natural).unwrap().unwrap();
            assert_eq!(proof.term, format!("_root_.{head}.mp «real»"));
            assert_eq!(proof.inputs[0].goal, real);
        }
    }

    #[test]
    fn conditional_laws_retain_nested_evidence_and_budget() {
        let [x, y, z, _] = terms("ℝ");
        let zero = json!(["number", "ℝ", "0"]);
        let product = binary("*", &y, &z);
        let goal = binary("<", &x, &binary("+", &product, &x));
        let method = "adding a positive quantity";
        let run = |budget| {
            let mut engine = Engine::fixture(&["x", "y", "z"], budget);
            engine.assume("positiveY", binary("<", &zero, &y));
            engine.assume("positiveZ", binary("<", &zero, &z));
            let result = prove(&mut engine, method, &goal);
            (result, budget - engine.remaining)
        };
        let (result, work) = run(512);
        let proof = result.unwrap().unwrap();
        assert_eq!(
            proof.term,
            "_root_.lt_add_of_pos_left «x» (_root_.mul_pos «positiveY» «positiveZ»)"
        );
        assert_eq!(proof.inputs[0].goal, binary("<", &zero, &product));
        assert_eq!(proof.inputs[0].inputs.len(), 2);
        assert_eq!(run(work).0.unwrap().unwrap().term, proof.term);
        assert_eq!(run(work - 1).0.unwrap_err(), "derive.exhausted");
        let mut engine = fixture();
        engine.assume("bound", binary("≤", &zero, &z));
        let goal = binary("≤", &x, &binary("+", &z, &x));
        let proof = prove(&mut engine, "adding a nonnegative quantity", &goal)
            .unwrap()
            .unwrap();
        assert_eq!(proof.term, "_root_.le_add_of_nonneg_left «bound»");
    }
}
