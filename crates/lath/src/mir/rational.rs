//! Exact written fractions and the premises of rational arithmetic.
//! A local calculation only selects a proof for subsequent kernel checking.

use super::alpha;
use serde_json::{json, Value};

pub(super) const MISSING: &str = "proof.nonzero_required";
const MISMATCH: &str = "proof.reason_type_mismatch";
const LIMIT: &str = "scope.limit";
const RANGE: &str = "fraction.range";
const ZERO: &str = "fraction.zero_denominator";

pub(super) fn reason(text: &str) -> bool {
    matches!(
        text,
        "common denominators" | "cross multiplication" | "cancellation"
    ) || text.starts_with("cancellation ")
}

// The reverse step on the right fixes both integer operands before
// checking the cross products. Every underscore is inferred by Lean.
// These are complete templates. No tactic text or user-supplied proof
// fragment is interpolated.
const COMMON: &str = "Eq.trans
    ( congrArg₂ HAdd.hAdd
        ( Eq.symm ( Rat.divInt_eq_div _ _ ) )
        ( Eq.symm ( Rat.divInt_eq_div _ _ ) ) )
    ( Eq.trans
        ( Rat.divInt_add_divInt _ _ ( of_decide_eq_true rfl ) ( of_decide_eq_true rfl ) )";
const CROSS: &str = "Eq.trans ( Eq.symm ( Rat.divInt_eq_div _ _ ) )";
const RIGHT: &str = "( Eq.symm ( Eq.trans
    ( Eq.symm ( Rat.divInt_eq_div _ _ ) )
    ( Iff.mpr ( Rat.divInt_eq_iff ( of_decide_eq_true rfl ) ( of_decide_eq_true rfl ) ) rfl ) ) )";

pub(crate) fn certificate(phrase: &str) -> Option<impl Iterator<Item = &'static str>> {
    let (start, end) = match phrase {
        "common denominators" => (COMMON, Some(")")),
        "cross multiplication" => (CROSS, None),
        _ => return None,
    };
    Some(
        start
            .split_ascii_whitespace()
            .chain(RIGHT.split_ascii_whitespace())
            .chain(end),
    )
}

pub(crate) fn reading<'a>(tokens: impl Iterator<Item = &'a str> + Clone) -> Option<&'static str> {
    ["common denominators", "cross multiplication"]
        .into_iter()
        .find(|name| certificate(name).is_some_and(|words| words.eq(tokens.clone())))
}

pub(crate) fn emit(phrase: &str) -> Option<String> {
    let words = certificate(phrase)?.map(|token| match token {
        "(" | ")" | "_" => token.to_owned(),
        _ => format!("_root_.{token}"),
    });
    Some(words.collect::<Vec<_>>().join(" "))
}

#[derive(PartialEq)]
struct Ratio {
    num: i128,
    den: i128,
}

impl Ratio {
    fn new(n: i128, d: i128) -> Result<Self, &'static str> {
        if d == 0 {
            return Err(ZERO);
        }
        let (mut a, mut b) = (n.checked_abs().ok_or(LIMIT)?, d.checked_abs().ok_or(LIMIT)?);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        let divisor = if d < 0 { -a } else { a };
        Ok(Self {
            num: n / divisor,
            den: d / divisor,
        })
    }

    fn add(self, other: Self) -> Result<Self, &'static str> {
        let x = self.num.checked_mul(other.den).ok_or(LIMIT)?;
        let y = other.num.checked_mul(self.den).ok_or(LIMIT)?;
        Self::new(
            x.checked_add(y).ok_or(LIMIT)?,
            self.den.checked_mul(other.den).ok_or(LIMIT)?,
        )
    }
}

fn parse(text: &str) -> Result<i128, &'static str> {
    text.parse::<i128>()
        .ok()
        .filter(|n| *n != i128::MIN)
        .ok_or(RANGE)
}

pub(super) fn literal(n: String, d: String) -> Value {
    let value = parse(&n).and_then(|a| Ratio::new(a, parse(&d)?));
    let mut info = json!({"written":[n,d]});
    match value {
        Ok(q) => info["value"] = json!([q.num.to_string(), q.den.to_string()]),
        Err(code) => info["error"] = json!(code),
    }
    info
}

pub(super) fn message(code: &str) -> &'static str {
    match code {
        ZERO => "A written rational fraction needs a nonzero denominator.",
        RANGE => "The fraction literal exceeds the supported integer range.",
        MISSING => "Show that the denominator is nonzero in ℚ before cancellation.",
        _ => "The stated fractions or the cited nonzero premise do not justify this equality.",
    }
}

fn signed(mut t: &Value) -> Result<i128, &'static str> {
    let mut negative = false;
    while t[0] == "neg" {
        negative = !negative;
        t = &t[2];
    }
    if t[0] != "number" || t[1] != "ℚ" {
        return Err(MISMATCH);
    }
    let value = parse(t[2].as_str().ok_or(MISMATCH)?)?;
    Ok(if negative { -value } else { value })
}

fn fraction(t: &Value) -> Result<Ratio, &'static str> {
    if t[0] != "/" || t[1] != "ℚ" {
        return Err(MISMATCH);
    }
    Ratio::new(signed(&t[2])?, signed(&t[3])?)
}

pub(super) fn nonzero(goal: &Value) -> Option<Value> {
    let x = &goal[2];
    (goal[0] == "="
        && x[0] == "/"
        && x[1] == "ℚ"
        && alpha(&x[2], &x[3])
        && goal[3] == json!(["number", "ℚ", "1"]))
    .then(|| json!(["≠", "Prop", x[3], ["number", "ℚ", "0"]]))
}

pub(super) fn check(phrase: &str, goal: &Value, facts: &[Value]) -> Result<(), &'static str> {
    if goal[0] != "=" {
        return Err(MISMATCH);
    }
    let (x, y) = (&goal[2], &goal[3]);
    let valid = match (phrase, facts) {
        ("common denominators", []) if x[0] == "+" => {
            fraction(&x[2])?.add(fraction(&x[3])?)? == fraction(y)?
        }
        ("cross multiplication", []) => fraction(x)? == fraction(y)?,
        ("cancellation", []) if nonzero(goal).is_some() => return Err(MISSING),
        ("cancellation", [h]) => nonzero(goal).is_some_and(|required| alpha(&required, h)),
        _ => false,
    };
    valid.then_some(()).ok_or(MISMATCH)
}
