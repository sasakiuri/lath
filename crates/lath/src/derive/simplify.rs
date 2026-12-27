//! A prefix of directed identity laws. The written right endpoint is
//! simplified forward, then its proof is read in reverse in the calculation.

use super::{algebra, mir::replacement, plan, Engine, LIMIT, SHAPE};
use serde_json::{json, Value};

const MAX_LINKS: usize = 32;

#[derive(Debug)]
pub(crate) struct Link {
    pub method: &'static str,
    pub law: &'static str,
    pub equality: Value,
    pub before: Value,
    pub after: Value,
    pub path: Vec<usize>,
    pub occurrence: usize,
    pub matches: usize,
    pub reverse: bool,
}

#[derive(Debug)]
pub(crate) struct Sequence {
    pub links: Vec<Link>,
    pub remaining: Option<Value>,
    pub status: &'static str,
}

fn next(term: &Value, path: &mut Vec<usize>) -> bool {
    if !matches!(term[0].as_str(), Some("+" | "*")) {
        return false;
    }
    for i in 0..2 {
        path.push(i);
        if next(&term[2 + i], path) {
            return true;
        }
        path.pop();
    }
    algebra::remove_identity(term).is_some()
}

fn contract(
    mut term: Value,
    path: Vec<usize>,
    reverse: bool,
    engine: &mut Engine<'_>,
) -> Result<Link, &'static str> {
    let old = term.clone();
    let mut focus = &mut term;
    for &i in &path {
        focus = &mut focus[2 + i];
    }
    let (method, law, operand) = algebra::remove_identity(focus).ok_or(SHAPE)?;
    let equality = json!(["=", "Prop", *focus, operand]);
    *focus = operand.clone();
    // For a right-hand reduction, the selected expression in the final
    // calculation is the surviving operand. Count it in the reduced side.
    let (before, after, needle) = if reverse {
        (term, old, &equality[3])
    } else {
        (old, term, &equality[2])
    };
    let sites = replacement::sites(&before, needle);
    let occurrence = sites.iter().position(|site| site == &path).ok_or(SHAPE)? + 1;
    engine.spend()?;
    engine
        .charge(equality.to_string().len() + before.to_string().len() + after.to_string().len())?;
    Ok(Link {
        method,
        law,
        equality,
        before,
        after,
        path,
        occurrence,
        matches: sites.len(),
        reverse,
    })
}

fn sequence(
    engine: &mut Engine<'_>,
    goal: &Value,
    scope: &[Value],
) -> Result<Sequence, &'static str> {
    let domain = goal[2][1].as_str().ok_or(SHAPE)?;
    if goal[0] != "="
        || goal[1] != "Prop"
        || !matches!(domain, "ℕ" | "ℝ")
        || ![&goal[2], &goal[3]]
            .into_iter()
            .all(|t| replacement::arithmetic(t, domain, scope))
    {
        return Err(SHAPE);
    }
    let mut links = Vec::new();
    let mut current = goal.clone();
    let status = loop {
        if current[2] == current[3] {
            break "complete";
        }
        let mut path = Vec::new();
        let reverse = !next(&current[2], &mut path);
        if reverse && !next(&current[3], &mut path) {
            break "stuck";
        }
        if engine.remaining == 0 || links.len() == MAX_LINKS {
            break "exhausted";
        }
        let side = if reverse { 3 } else { 2 };
        let link = contract(current[side].take(), path, reverse, engine)?;
        current[side] = if reverse { &link.before } else { &link.after }.clone();
        links.push(link);
    };
    let remaining = (status != "complete").then_some(current);
    Ok(Sequence {
        links,
        remaining,
        status,
    })
}

pub(crate) fn plan(report: &Value, entry: &Value, budget: u16) -> Result<Sequence, &'static str> {
    let goal = &entry["goal"];
    if goal.to_string().len() > 32 * 1024 || budget > 4096 {
        return Err(LIMIT);
    }
    let mut engine = plan::engine(&report["resolution"], entry, budget.into())?;
    sequence(&mut engine, goal, entry["context"].as_array().ok_or(SHAPE)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reduce(domain: &str, budget: usize, left: Value, right: Value) -> Sequence {
        let mut e = Engine::fixture(&["x"], budget);
        let goal = json!(["=", "Prop", left, right]);
        assert_eq!(goal[2][1], domain);
        let plan = sequence(&mut e, &goal, &[json!("x")]).unwrap();
        assert_eq!(e.remaining + plan.links.len(), budget);
        plan
    }

    #[test]
    fn both_sides_share_one_allowance() {
        for d in ["ℕ", "ℝ"] {
            let x = json!(["reference", d, "x"]);
            let zero = json!(["number", d, "0"]);
            let one = json!(["number", d, "1"]);
            let left = json!(["*", d, ["+", d, x, zero], one]);
            let right = json!(["*", d, one, ["+", d, zero, x]]);
            let full = reduce(d, 4, left.clone(), right.clone());
            assert_eq!(full.status, "complete");
            assert!(full.remaining.is_none());
            assert_eq!(
                full.links.iter().map(|l| l.law).collect::<Vec<_>>(),
                ["add_zero", "mul_one", "zero_add", "one_mul"]
            );
            for n in 0..4 {
                let part = reduce(d, n, left.clone(), right.clone());
                assert_eq!(part.status, "exhausted");
                let remaining = part.remaining.unwrap();
                let link = &full.links[n];
                assert_eq!(
                    remaining[if link.reverse { 3 } else { 2 }],
                    if link.reverse {
                        &link.after
                    } else {
                        &link.before
                    }
                    .clone()
                );
            }
            let bad = reduce(d, 8, json!(["*", d, x, zero]), x.clone());
            assert_eq!(bad.status, "stuck");
            assert!(bad.links.is_empty());
        }
    }

    #[test]
    fn reverse_counts_the_operand_after_reduction() {
        let x = json!(["reference", "ℕ", "x"]);
        let twice = json!(["+", "ℕ", x, x]);
        let goal = json!(["+", "ℕ", x, ["+", "ℕ", x, ["number", "ℕ", "0"]]]);
        let plan = reduce("ℕ", 1, twice.clone(), goal.clone());
        let [link] = plan.links.as_slice() else {
            panic!()
        };
        assert!(link.reverse);
        assert_eq!((link.occurrence, link.matches), (2, 2));
        assert_eq!(link.path, [1]);
        assert_eq!((&link.before, &link.after), (&twice, &goal));
    }
}
