//! Explicit scalar inequalities and equalities. Each rule consumes only its
//! written premises. Lean still checks the instantiated proof and all casts.
use super::alpha;
use serde_json::{json, Value};

// A dollar sign is one resolved proof reference, never user-supplied Lean.
// Keep import and export spellings together. Only a complete checked replay
// may accept a proposed reading of an imported term.
pub(crate) const RULES: &[(&str, &[&str])] = &[
    ("absolute value bound", &["le_abs_self", "_"]),
    ("comparison of squares", &["abs_le_of_sq_le_sq", "$", "$"]),
    ("totality of order", &["le_total", "_", "_"]),
    ("nonpositive difference", &["sub_nonpos.mpr", "$"]),
    ("nonnegative difference", &["sub_nonneg.mpr", "$"]),
    ("left maximum", &["max_eq_left", "$"]),
    ("right maximum", &["max_eq_right", "$"]),
    (
        "adding on the left",
        &["add_le_add", "(", "le_refl", "_", ")", "$"],
    ),
    (
        "halving both sides",
        &["div_le_div_of_nonneg_right", "$", "zero_le_two"],
    ),
    ("regrouping a difference", &["add_sub", "_", "_", "_"]),
    ("division of a difference", &["sub_div", "_", "_", "_"]),
    ("halving a double", &["add_self_div_two", "_"]),
    ("two divided by two", &["div_self", "two_ne_zero"]),
    ("cancellation", &["div_self", "$"]),
    ("casting equality", &["congrArg", "Rat.cast", "$"]),
    ("cancelling denominator", &["div_mul_cancel₀", "_", "$"]),
    (
        "cancelling positive denominator",
        &["div_mul_cancel₀", "_", "(", "ne_of_gt", "$", ")"],
    ),
    ("division by zero", &["div_zero", "_"]),
    ("zero factor", &["mul_zero", "_"]),
    ("reversing equality", &["Eq.symm", "$"]),
    ("substitution", &["by", "rw", "[", "$", "]"]),
];

pub(crate) fn phrase(text: &str, count: usize) -> Option<&str> {
    text.rsplitn(count + 1, ' ').nth(count)
}

/// A reading must point back to the corresponding elaborated application.
/// Lean elaborates one forward rewrite into transport along an equality.
pub(crate) fn head(text: &str) -> Option<&'static str> {
    if let Some(mut proof) = super::rational::certificate(text) {
        return proof.next();
    }
    RULES.iter().find_map(|(label, args)| {
        let arity = args.iter().filter(|s| **s == "$").count();
        if phrase(text, arity)? != *label {
            return None;
        }
        Some(if args[0] == "by" { "Eq.mpr" } else { args[0] })
    })
}

pub(crate) fn emit(phrase: &str, refs: &[String]) -> Option<String> {
    if refs.is_empty() {
        if let Some(proof) = super::rational::emit(phrase) {
            return Some(proof);
        }
    }
    let (_, words) = RULES.iter().find(|(name, _)| *name == phrase)?;
    let mut refs = refs.iter();
    let mut term = vec![];
    for word in *words {
        term.push(match *word {
            "$" => refs.next()?.to_owned(),
            "by" | "rw" | "[" | "]" | "(" | ")" | "_" => (*word).to_owned(),
            _ => crate::target_mir::library(word),
        });
    }
    refs.next().is_none().then(|| term.join(" "))
}

pub(crate) fn reading(words: &[&str]) -> Option<String> {
    if let Some(phrase) = super::rational::reading(words.iter().copied()) {
        return Some(phrase.to_owned());
    }
    RULES.iter().find_map(|(name, pattern)| {
        if words.len() != pattern.len() {
            return None;
        }
        let mut text = name.to_string();
        for (slot, word) in pattern.iter().zip(words) {
            if *slot == "$" {
                text.push(' ');
                text.push_str(word);
            } else if slot != word {
                return None;
            }
        }
        Some(text)
    })
}

fn number(t: &Value, n: &str) -> bool {
    *t == json!(["number", "ℝ", n])
}

fn binary(t: &Value, op: &str, a: &Value, b: &Value) -> bool {
    t[0] == op && alpha(&t[2], a) && alpha(&t[3], b)
}

fn half(t: &Value, a: &Value) -> bool {
    t[0] == "/" && alpha(&t[2], a) && number(&t[3], "2")
}

// Verify a genuine left-to-right replacement in a scalar context. Do not
// accept a reflexive goal, an unrelated equality or a changed operator.
fn substitution(x: &Value, y: &Value, from: &Value, to: &Value) -> bool {
    if alpha(x, y) {
        return false;
    }
    if alpha(x, from) && alpha(y, to) {
        return true;
    }
    if x[0] != y[0] || x[1] != y[1] {
        return false;
    }
    let args = match x[0].as_str() {
        Some("abs" | "^ 2") => 2..3,
        Some("+" | "-" | "*" | "/" | "max") => 2..4,
        _ => return false,
    };
    args.into_iter()
        .all(|i| alpha(&x[i], &y[i]) || substitution(&x[i], &y[i], from, to))
}

/// Cancellation is directional. Both occurrences of the denominator
/// and the surviving numerator must refer to the original terms.
pub(super) fn required_nonzero(goal: &Value) -> Option<Value> {
    let product = &goal[2];
    let quotient = &product[2];
    (goal[0] == "="
        && product[0] == "*"
        && product[1] == "ℝ"
        && quotient[0] == "/"
        && alpha(&quotient[3], &product[3])
        && alpha(&quotient[2], &goal[3]))
    .then(|| json!(["≠", "Prop", product[3], ["number", "ℝ", "0"]]))
}

pub(super) fn check(text: &str, goal: &Value, facts: &[Value]) -> Result<(), &'static str> {
    let (x, y) = (&goal[2], &goal[3]);
    let phrase = phrase(text, facts.len()).ok_or("proof.missing_premise")?;
    if super::rational::reason(phrase) {
        return super::rational::check(phrase, goal, facts);
    }
    let valid = match (phrase, goal[0].as_str(), facts) {
        ("totality of order", Some("∨"), []) => {
            x[0] == "≤" && x[2][1] == "ℝ" && binary(y, "≤", &x[3], &x[2])
        }
        // Eq.symm is polymorphic. Still require the written premise
        // to have exactly the reversed endpoints, including their types.
        ("reversing equality", Some("="), [h]) => binary(h, "=", y, x),
        _ if x[1] != "ℝ" || y[1] != "ℝ" => false,
        ("casting equality", Some("="), [h]) => {
            x[0] == "↑"
                && y[0] == "↑"
                && x[2][1] == "ℚ"
                && y[2][1] == "ℚ"
                && binary(h, "=", &x[2], &y[2])
        }
        ("division by zero", Some("="), []) => x[0] == "/" && number(&x[3], "0") && number(y, "0"),
        ("zero factor", Some("="), []) => x[0] == "*" && number(&x[3], "0") && number(y, "0"),
        ("cancelling denominator" | "cancelling positive denominator", Some("="), [])
            if required_nonzero(goal).is_some() =>
        {
            return Err(super::rational::MISSING)
        }
        ("cancelling denominator", Some("="), [h]) => {
            required_nonzero(goal).is_some_and(|need| alpha(&need, h))
        }
        ("cancelling positive denominator", Some("="), [h]) => {
            required_nonzero(goal).is_some_and(|need| binary(h, "<", &need[3], &need[2]))
        }
        ("absolute value bound", Some("≤"), []) => y[0] == "abs" && alpha(x, &y[2]),
        ("comparison of squares", Some("≤"), [sq, sign]) => {
            if !(sign[0] == "≤" && number(&sign[2], "0") && alpha(&sign[3], y)) {
                return Err("proof.nonnegative_bound");
            }
            x[0] == "abs"
                && sq[0] == "≤"
                && sq[2][0] == "^ 2"
                && sq[3][0] == "^ 2"
                && alpha(&sq[2][2], &x[2])
                && alpha(&sq[3][2], y)
        }
        ("nonpositive difference", Some("≤"), [h]) => {
            h[0] == "≤" && binary(x, "-", &h[2], &h[3]) && number(y, "0")
        }
        ("nonnegative difference", Some("≤"), [h]) => {
            h[0] == "≤" && binary(y, "-", &h[3], &h[2]) && number(x, "0")
        }
        ("left maximum", Some("="), [h]) => {
            x[0] == "max" && alpha(&x[2], y) && binary(h, "≤", &x[3], y)
        }
        ("right maximum", Some("="), [h]) => {
            x[0] == "max" && alpha(&x[3], y) && binary(h, "≤", &x[2], y)
        }
        ("adding on the left", Some("≤"), [h]) => {
            x[0] == "+" && y[0] == "+" && alpha(&x[2], &y[2]) && binary(h, "≤", &x[3], &y[3])
        }
        ("halving both sides", Some("≤"), [h]) => h[0] == "≤" && half(x, &h[2]) && half(y, &h[3]),
        ("regrouping a difference", Some("="), []) => {
            x[0] == "+"
                && x[3][0] == "-"
                && y[0] == "-"
                && binary(&y[2], "+", &x[2], &x[3][2])
                && alpha(&y[3], &x[3][3])
        }
        ("division of a difference", Some("="), []) => {
            x[0] == "/"
                && x[2][0] == "-"
                && y[0] == "-"
                && binary(&y[2], "/", &x[2][2], &x[3])
                && binary(&y[3], "/", &x[2][3], &x[3])
        }
        ("halving a double", Some("="), []) => {
            x[0] == "/" && number(&x[3], "2") && binary(&x[2], "+", y, y)
        }
        ("two divided by two", Some("="), []) => {
            x[0] == "/" && number(&x[2], "2") && number(&x[3], "2") && number(y, "1")
        }
        ("substitution", Some("="), [h]) => {
            h[0] == "=" && h[2][1] == "ℝ" && substitution(x, y, &h[2], &h[3])
        }
        _ => false,
    };
    valid.then_some(()).ok_or(match phrase {
        "absolute value bound" | "comparison of squares" => "proof.absolute_value",
        _ => "proof.scalar",
    })
}
