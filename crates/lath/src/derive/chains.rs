//! Deterministic breadth-first traversal. Keep paths of distinct strictness
//! separate and construct proof terms only for the selected edges.
use super::{Attempt, Engine, Proof, SHAPE};
use serde_json::{json, Value};
use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy)]
struct Edge {
    index: usize,
    reverse: bool,
}

fn apply(
    engine: &mut Engine<'_>,
    g: &Value,
    rule: &str,
    inputs: Vec<Proof>,
) -> Result<Proof, &'static str> {
    let mut term = format!("_root_.{rule}");
    for proof in &inputs {
        term.push(' ');
        term.push_str(&proof.arg());
    }
    engine.step(g, rule, term, inputs)?.ok_or(SHAPE)
}

fn compose(engine: &mut Engine<'_>, g: &Value, path: &[Edge]) -> Attempt {
    let mut prefix: Option<Proof> = None;
    for edge in path {
        let mut proof = engine.facts[edge.index].clone();
        if edge.reverse {
            let goal = json!(["=", "Prop", proof.goal[3], proof.goal[2]]);
            proof = apply(engine, &goal, "Eq.symm", vec![proof])?;
        }
        if proof.goal[0] == "=" && g[0] != "=" {
            let goal = json!(["≤", "Prop", proof.goal[2], proof.goal[3]]);
            proof = apply(engine, &goal, "le_of_eq", vec![proof])?;
        }
        if let Some(prior) = prefix {
            if prior.goal[3] != proof.goal[2] {
                return Err(SHAPE);
            }
            let (op, rule) = match (prior.goal[0].as_str(), proof.goal[0].as_str()) {
                (Some("="), Some("=")) => ("=", "Eq.trans"),
                (Some("≤"), Some("≤")) => ("≤", "le_trans"),
                (Some("<"), Some("≤")) => ("<", "lt_of_lt_of_le"),
                (Some("≤"), Some("<")) => ("<", "lt_of_le_of_lt"),
                (Some("<"), Some("<")) => ("<", "lt_trans"),
                _ => return Err(SHAPE),
            };
            let goal = json!([op, "Prop", prior.goal[2], proof.goal[3]]);
            proof = apply(engine, &goal, rule, vec![prior, proof])?;
        }
        prefix = Some(proof);
    }
    let mut p = prefix.ok_or(SHAPE)?;
    if p.goal[0] == "<" && g[0] == "≤" {
        p = apply(engine, g, "le_of_lt", vec![p])?;
    }
    if &p.goal != g {
        return Err(SHAPE);
    }
    Ok(Some(p))
}

pub(super) fn prove(engine: &mut Engine<'_>, g: &Value, named: bool) -> Attempt {
    let mut queue = VecDeque::from([(Vec::<Edge>::new(), false)]);
    let mut seen = BTreeSet::new();
    while let Some((path, strict)) = queue.pop_front() {
        let endpoint = match path.last() {
            None => &g[2],
            Some(e) => &engine.facts[e.index].goal[if e.reverse { 2 } else { 3 }],
        }
        .clone();
        for i in 0..engine.facts.len() {
            engine.spend()?;
            let rel = &engine.facts[i].goal;
            if !matches!(rel[0].as_str(), Some("=" | "≤" | "<"))
                || (g[0] == "=" && rel[0] != "=")
                || (named && g[0] == "≤" && rel[0] == "<")
                || (path.len() > 1 && path.iter().any(|e| e.index == i))
            {
                continue;
            }
            let reverse = rel[0] == "=" && endpoint != rel[2] && endpoint == rel[3];
            if !reverse && endpoint != rel[2] {
                continue;
            }
            let next = &rel[if reverse { 2 } else { 3 }];
            let stronger = strict || rel[0] == "<";
            let mut edges = path.clone();
            edges.push(Edge { index: i, reverse });
            if next == &g[3] && (g[0] != "<" || stronger) && (!named || edges.len() >= 2) {
                if let Some(proof) = compose(engine, g, &edges)? {
                    if engine.accepts(&proof.inputs) {
                        return Ok(Some(proof));
                    }
                }
                continue;
            }
            // A direct two-input rule may consume an explicit reflexive
            // edge, even twice. Longer searches may not leave and revisit
            // either endpoint just to turn a single fact into a chain.
            if named
                && ((edges.len() > 1 && (next == &g[3] || next == &g[2]))
                    || (!path.is_empty() && (endpoint == g[2] || endpoint == g[3])))
            {
                continue;
            }
            if edges.len() < 8 && seen.insert((next.to_string(), stronger)) {
                queue.push_back((edges, stronger));
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn relation(x: &str, op: &str, y: &str) -> Value {
        json!([op, "Prop", ["reference", "ℝ", x], ["reference", "ℝ", y]])
    }

    #[test]
    fn reversed_equalities_and_strict_links() {
        let mut e = Engine::fixture(&["a", "b", "c", "d"], 512);
        e.assume("p", relation("b", "=", "a"));
        e.assume("q", relation("b", "≤", "c"));
        e.assume("r", relation("c", "<", "d"));
        let proof = prove(&mut e, &relation("a", "<", "d"), true)
            .unwrap()
            .unwrap();
        assert_eq!(proof.term,"_root_.lt_of_le_of_lt (_root_.le_trans (_root_.le_of_eq (_root_.Eq.symm «p»)) «q») «r»");
        for goal in [
            relation("d", "<", "a"),
            relation("a", "=", "c"),
            relation("a", "≤", "d"),
            relation("b", "≤", "c"),
        ] {
            assert!(prove(&mut e, &goal, true).unwrap().is_none());
        }
    }

    #[test]
    fn strict_and_weak_paths_remain_distinct() {
        let mut e = Engine::fixture(&["a", "b", "c", "d"], 512);
        for (name, x, op, y) in [
            ("short", "a", "≤", "c"),
            ("first", "a", "<", "b"),
            ("second", "b", "<", "c"),
            ("last", "c", "≤", "d"),
        ] {
            e.assume(name, relation(x, op, y));
        }
        let strict = prove(&mut e, &relation("a", "<", "d"), true)
            .unwrap()
            .unwrap();
        assert_eq!(
            strict.term,
            "_root_.lt_of_lt_of_le (_root_.lt_trans «first» «second») «last»"
        );
        let weak = prove(&mut e, &relation("a", "≤", "d"), true)
            .unwrap()
            .unwrap();
        assert_eq!(weak.term, "_root_.le_trans «short» «last»");
    }
}
