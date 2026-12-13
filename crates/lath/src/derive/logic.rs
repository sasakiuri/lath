//! Bounded propositional inference over the current obligation's local facts.
//! A generated assumption is available only while constructing its lambda.

use super::{Attempt, Engine, Proof, SHAPE};
use crate::mir;
use serde_json::{json, Value};

fn implication(a: &Value, b: &Value) -> Value {
    json!(["→", "Prop", a, b])
}

fn apply(e: &mut Engine<'_>, goal: &Value, rule: &str, inputs: Vec<Proof>) -> Attempt {
    let mut term = format!("_root_.{rule}");
    for proof in &inputs {
        term.push(' ');
        term.push_str(&proof.arg());
    }
    e.step(goal, rule, term, inputs)
}

fn lambda(e: &mut Engine<'_>, goal: &Value, domain: &Value, body: &Value) -> Attempt {
    e.spend()?;
    // Author names start with an ASCII letter. The decreasing budget also
    // separates nested binders, including after a failed attempt.
    let name = format!("«_lathHyp{}»", e.remaining);
    let local = e
        .step(domain, "assumption", name.clone(), vec![])?
        .ok_or(SHAPE)?;
    let base = e.facts.len();
    e.facts.push(local);
    // This subgoal is meaningful only with the temporary assumption.
    // Never report it as a missing premise of the enclosing obligation.
    let result = e.infer("", body);
    e.facts.truncate(base);
    let Some(proof) = result? else {
        return Ok(None);
    };
    e.step(
        goal,
        "fun",
        format!("fun {name} => {}", proof.term),
        vec![proof],
    )
}

fn introduce(e: &mut Engine<'_>, g: &Value) -> Attempt {
    e.spend()?;
    let (a, b) = (&g[2], &g[3]);
    match g[0].as_str() {
        Some("→") => lambda(e, g, a, b),
        Some("¬") => lambda(e, g, a, &json!(["⊥", "Prop"])),
        Some("∧" | "↔") => {
            let (rule, lhs, rhs) = if g[0] == "∧" {
                ("And.intro", a.clone(), b.clone())
            } else {
                ("Iff.intro", implication(a, b), implication(b, a))
            };
            let Some(left) = e.premise(&lhs)? else {
                return Ok(None);
            };
            let Some(right) = e.premise(&rhs)? else {
                return Ok(None);
            };
            apply(e, g, rule, vec![left, right])
        }
        Some("∨") => {
            for (rule, side) in [("Or.inl", a), ("Or.inr", b)] {
                if let Some(p) = e.premise(side)? {
                    return apply(e, g, rule, vec![p]);
                }
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

fn available(e: &mut Engine<'_>, goal: &Value) -> Result<bool, &'static str> {
    for index in 0..e.facts.len() {
        e.spend()?;
        if mir::alpha(&e.facts[index].goal, goal) {
            return Ok(true);
        }
    }
    Ok(false)
}

// Add projections in source order. They are temporary proof terms, not
// assumptions. Subsequent applications can cite the entire derivation.
fn project(e: &mut Engine<'_>, g: &Value) -> Attempt {
    let mut index = 0;
    while index < e.facts.len() {
        e.spend()?;
        let p = &e.facts[index];
        index += 1;
        let rules = match p.goal[0].as_str() {
            Some("⊥") => return apply(e, g, "False.elim", vec![p.clone()]),
            Some("∧") => ["And.left", "And.right"],
            Some("↔") => ["Iff.mp", "Iff.mpr"],
            _ => continue,
        };
        let source = p.clone();
        for (slot, rule) in rules.into_iter().enumerate() {
            e.spend()?;
            let side = &source.goal[2 + slot];
            let target = if source.goal[0] == "∧" {
                side.clone()
            } else {
                implication(side, &source.goal[3 - slot])
            };
            if available(e, &target)? {
                continue;
            }
            let proven = apply(e, &target, rule, vec![source.clone()])?.ok_or(SHAPE)?;
            if mir::alpha(&target, g) {
                return Ok(Some(proven));
            }
            e.facts.push(proven);
        }
    }
    Ok(None)
}

fn eliminate(e: &mut Engine<'_>, g: &Value) -> Attempt {
    let mut can_contradict = false;
    for index in 0..e.facts.len() {
        e.spend()?;
        let f = &e.facts[index];
        match f.goal[0].as_str() {
            Some("¬") => {
                if f.goal[2][0] == "¬" && mir::alpha(&f.goal[2][2], g) {
                    return apply(e, g, "Classical.byContradiction", vec![f.clone()]);
                }
                can_contradict = true;
                if g[0] != "⊥" {
                    continue;
                }
            }
            Some("→") => {
                can_contradict |= f.goal[3][0] == "⊥";
                if !mir::alpha(&f.goal[3], g) {
                    continue;
                }
            }
            _ => continue,
        }
        let function = f.clone();
        if let Some(argument) = e.premise(&function.goal[2])? {
            let term = format!("{} {}", function.arg(), argument.arg());
            return e.step(g, "application", term, vec![function, argument]);
        }
    }
    if let Some(proof) = introduce(e, g)? {
        return Ok(Some(proof));
    }
    for index in 0..e.facts.len() {
        e.spend()?;
        if e.facts[index].goal[0] != "∨" {
            continue;
        }
        let either = e.facts[index].clone();
        let (a, b) = (&either.goal[2], &either.goal[3]);
        // If one case is already in scope that branch would have to prove the
        // same goal with no new information. This also prevents splitting
        // the same disjunction again inside either of its own branches.
        if available(e, a)? || available(e, b)? {
            continue;
        }
        let Some(left) = lambda(e, &implication(a, g), a, g)? else {
            continue;
        };
        let Some(right) = lambda(e, &implication(b, g), b, g)? else {
            continue;
        };
        return apply(e, g, "Or.elim", vec![either, left, right]);
    }
    if can_contradict && g[0] != "⊥" {
        if let Some(absurd) = e.premise(&json!(["⊥", "Prop"]))? {
            return apply(e, g, "False.elim", vec![absurd]);
        }
    }
    Ok(None)
}

pub(super) fn prove(e: &mut Engine<'_>, g: &Value) -> Attempt {
    if g[1] != "Prop" || matches!(g[0].as_str(), Some("=" | "<" | "≤")) {
        return Ok(None);
    }
    let base = e.facts.len();
    let result = match project(e, g) {
        Ok(None) => eliminate(e, g),
        result => result,
    };
    e.facts.truncate(base);
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    fn atom(name: &str) -> Value {
        json!(["reference", "Prop", name])
    }

    fn neg(a: &Value) -> Value {
        json!(["¬", "Prop", a])
    }

    fn derive(e: &mut Engine<'_>, g: &Value) -> Proof {
        let n = e.facts.len();
        let proof = e
            .premise(g)
            .unwrap()
            .unwrap_or_else(|| panic!("missing proof of {g}"));
        assert_eq!(proof.goal, *g);
        assert_eq!(e.facts.len(), n);
        assert!(e.active.is_empty());
        proof
    }

    #[test]
    fn introductions_and_eliminations() {
        let (p, q, r) = (atom("P"), atom("Q"), atom("R"));
        let pq = json!(["∧", "Prop", p, q]);
        let qp = json!(["∧", "Prop", q, p]);
        let mut e = Engine::fixture(&["P", "Q", "R"], 512);
        let exchange = derive(&mut e, &json!(["↔", "Prop", pq, qp]));
        assert_eq!(exchange.rule, "Iff.intro");
        for arrow in &exchange.inputs {
            assert_eq!(arrow.rule, "fun");
            let pair = &arrow.inputs[0];
            assert_eq!(pair.rule, "And.intro");
            assert_eq!(pair.inputs[0].rule, "And.right");
            assert_eq!(pair.inputs[1].rule, "And.left");
        }

        e.assume("link", json!(["↔", "Prop", p, q]));
        assert_eq!(
            derive(&mut e, &implication(&p, &q)).term,
            "_root_.Iff.mp «link»"
        );
        assert_eq!(
            derive(&mut e, &implication(&q, &p)).term,
            "_root_.Iff.mpr «link»"
        );
        e.assume("given", p.clone());
        assert_eq!(derive(&mut e, &q).term, "(_root_.Iff.mp «link») «given»");

        let mut e = Engine::fixture(&[], 512);
        let goal = implication(&implication(&p, &q), &implication(&neg(&q), &neg(&p)));
        let proof = derive(&mut e, &goal);
        assert_eq!(proof.rule, "fun");
        let names: Vec<_> = proof
            .term
            .split("fun ")
            .skip(1)
            .map(|s| s.split(' ').next().unwrap())
            .collect();
        assert_eq!(names.len(), 3);
        for (i, name) in names.iter().enumerate() {
            assert!(name.starts_with("«_lathHyp") && name.ends_with('»'));
            assert!(!names[..i].contains(name));
            assert_eq!(proof.term.matches(name).count(), 2);
        }
        let proof = derive(&mut e, &implication(&neg(&neg(&p)), &p));
        assert_eq!(proof.inputs[0].rule, "Classical.byContradiction");

        e.assume("yes", p.clone());
        e.assume("no", neg(&p));
        assert_eq!(derive(&mut e, &json!(["⊥", "Prop"])).term, "«no» «yes»");
        assert_eq!(derive(&mut e, &r).term, "_root_.False.elim («no» «yes»)");
        let mut e = Engine::fixture(&[], 512);
        e.assume("impossible", json!(["⊥", "Prop"]));
        assert_eq!(derive(&mut e, &r).term, "_root_.False.elim «impossible»");
    }

    #[test]
    fn scoped_cases() {
        let (p, q, r) = (atom("P"), atom("Q"), atom("R"));
        let either = json!(["∨", "Prop", p, q]);
        let mut e = Engine::fixture(&[], 512);
        e.assume("either", either.clone());
        let proof = derive(&mut e, &json!(["∨", "Prop", q, p]));
        assert_eq!(proof.rule, "Or.elim");
        assert_eq!(proof.inputs[0].term, "«either»");
        assert_eq!(proof.inputs[1].inputs[0].rule, "Or.inr");
        assert_eq!(proof.inputs[2].inputs[0].rule, "Or.inl");
        assert!(e.premise(&p).unwrap().is_none());
        assert!(e.premise(&q).unwrap().is_none());
        assert_eq!(e.facts.len(), 1);

        let mut e = Engine::fixture(&[], 512);
        e.assume("either", either);
        e.assume("left", implication(&p, &r));
        assert!(e.premise(&r).unwrap().is_none());
        assert_eq!(e.facts.len(), 2);
        e.assume("right", implication(&q, &r));
        let proof = derive(&mut e, &r);
        assert_eq!(proof.rule, "Or.elim");
        assert!(proof.uses("left") && proof.uses("right") && proof.uses("either"));
    }

    #[test]
    fn cycles_and_exhaustion() {
        let (p, q) = (atom("P"), atom("Q"));
        let mut e = Engine::fixture(&[], 512);
        e.assume("forward", implication(&p, &q));
        e.assume("backward", implication(&q, &p));
        assert!(e.premise(&q).unwrap().is_none());
        let either = json!(["∨", "Prop", p, q]);
        let mut e = Engine::fixture(&[], 512);
        e.assume("first", either.clone());
        e.assume("again", either);
        assert!(e.premise(&p).unwrap().is_none());
        assert_eq!(e.facts.len(), 2);

        let mut e = Engine::fixture(&[], 4);
        assert!(matches!(
            e.premise(&implication(&p, &p)),
            Err(super::super::EXHAUSTED)
        ));
        assert!(e.facts.is_empty() && e.active.is_empty());
        let mut e = Engine::fixture(&[], 8);
        e.assume("pair", json!(["∧", "Prop", p, q]));
        assert!(matches!(
            e.premise(&json!(["∧", "Prop", q, p])),
            Err(super::super::EXHAUSTED)
        ));
        assert_eq!(e.facts.len(), 1);
        assert!(e.active.is_empty());
        for op in ["=", "≤", "<"] {
            let mut e = Engine::fixture(&[], 0);
            let x = json!(["reference", "ℝ", "x"]);
            assert!(prove(&mut e, &json!([op, "Prop", x, x])).unwrap().is_none());
        }
    }
}
