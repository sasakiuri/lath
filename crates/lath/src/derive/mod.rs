//! Construct proof terms from fresh, scoped, typed obligations. Derivation
//! alone never changes a verdict. Verification follows the explicit compiler's
//! independent baseline, closure audit and two kernel checks.
mod algebra;
mod chains;
mod logic;
mod normalize;
mod plan;
pub(crate) mod simplify;
pub(crate) use algebra::identity;

use crate::{explicit, mir, target_mir, worker::Worker};
use serde_json::{json, Value};
use std::collections::BTreeMap;

type Attempt = Result<Option<Proof>, &'static str>;
const SHAPE: &str = "derive.invalid";
const LIMIT: &str = "derive.limit";
const EXHAUSTED: &str = "derive.exhausted";
const MAX_BYTES: usize = 4 * 1024 * 1024;

#[derive(Clone, Debug)]
struct Proof {
    goal: Value,
    term: String,
    rule: String,
    inputs: Vec<Proof>,
    source: Option<String>,
}

impl Proof {
    fn arg(&self) -> String {
        if self.term.contains(' ') {
            format!("({})", self.term)
        } else {
            self.term.clone()
        }
    }

    fn from_fact(goal: Value, name: &str, id: &str) -> Self {
        Self {
            goal,
            term: format!("«{name}»"),
            rule: "local".into(),
            inputs: vec![],
            source: Some(id.into()),
        }
    }

    #[cfg(test)]
    fn uses(&self, id: &str) -> bool {
        self.source.as_deref() == Some(id) || self.inputs.iter().any(|p| p.uses(id))
    }
}

struct Engine<'a> {
    names: BTreeMap<&'a str, &'a str>,
    facts: Vec<Proof>,
    guided: bool,
    remaining: usize,
    space: usize,
    active: Vec<(Value, usize)>,
    blocked_on: Option<Value>,
}

impl Engine<'_> {
    #[cfg(test)]
    fn fixture(ids: &[&'static str], budget: usize) -> Engine<'static> {
        Engine {
            names: ids.iter().map(|&x| (x, x)).collect(),
            facts: vec![],
            guided: false,
            remaining: budget,
            space: MAX_BYTES,
            active: vec![],
            blocked_on: None,
        }
    }

    #[cfg(test)]
    fn assume(&mut self, name: &str, goal: Value) {
        self.facts.push(Proof::from_fact(goal, name, name));
    }

    // A since block constrains the final inference only. Nested proofs
    // resolve their own premises normally.
    fn accepts(&self, inputs: &[Proof]) -> bool {
        !self.guided
            || self.active.len() != 1
            || inputs
                .iter()
                .any(|p| p.source.is_some() && p.source == self.facts[0].source)
    }

    fn spend(&mut self) -> Result<(), &'static str> {
        self.remaining = self.remaining.checked_sub(1).ok_or(EXHAUSTED)?;
        Ok(())
    }

    fn charge(&mut self, bytes: usize) -> Result<(), &'static str> {
        self.space = self.space.checked_sub(bytes).ok_or(LIMIT)?;
        Ok(())
    }

    fn step(&mut self, goal: &Value, rule: &str, term: String, inputs: Vec<Proof>) -> Attempt {
        self.spend()?;
        if term.len() > 32768
            || term.contains(['\n', '\r', '\0'])
            || term.is_empty()
            || goal[1] != "Prop"
        {
            return Err(LIMIT);
        }
        self.charge(term.len() + goal.to_string().len())?;
        Ok(Some(Proof {
            goal: goal.clone(),
            term,
            rule: rule.into(),
            inputs,
            source: None,
        }))
    }

    // Emit only closed grammar operations and exact references from the
    // current unit. A numeral carries its domain even inside a subproof.
    fn scalar(&self, v: &Value) -> Result<String, &'static str> {
        let op = v[0].as_str().ok_or(SHAPE)?;
        let typ = v[1].as_str().ok_or(SHAPE)?;
        let a = &v[2];
        let b = &v[3];
        match op {
            "reference" => {
                let name = self.names.get(a.as_str().ok_or(SHAPE)?).ok_or(SHAPE)?;
                Ok(format!("«{name}»"))
            }
            "number" if mir::scalar_domain(typ) => {
                let n = a
                    .as_str()
                    .filter(|x| !x.is_empty() && x.bytes().all(|c| c.is_ascii_digit()))
                    .ok_or(SHAPE)?;
                Ok(format!("({n} : {typ})"))
            }
            "+" | "-" | "*" | "/" => Ok(format!("({} {op} {})", self.scalar(a)?, self.scalar(b)?)),
            "^ 2" => Ok(format!("({} ^ (2 : ℕ))", self.scalar(a)?)),
            "↑" | "↑ℤ" | "↑ℚ" => Ok(format!("(↑{} : {typ})", self.scalar(a)?)),
            "neg" => Ok(format!("(-{})", self.scalar(a)?)),
            "apply" => Ok(format!("({} {})", self.scalar(a)?, self.scalar(b)?)),
            _ => Err(SHAPE),
        }
    }

    fn fact(&mut self, goal: &Value) -> Attempt {
        for index in 0..self.facts.len() {
            self.spend()?;
            if mir::alpha(&self.facts[index].goal, goal) {
                let p = &self.facts[index];
                let size = p.goal.to_string().len() + p.term.len();
                self.charge(size)?;
                return Ok(Some(self.facts[index].clone()));
            }
        }
        Ok(None)
    }

    fn reflexive(&mut self, g: &Value) -> Attempt {
        if !mir::reflexive(g) {
            return Ok(None);
        }
        match g[0].as_str() {
            Some("=") => self.step(g, "rfl", "rfl".into(), vec![]),
            Some("≤") => self.step(g, "le_refl", "_root_.le_refl _".into(), vec![]),
            _ => Ok(None),
        }
    }

    fn direct(&mut self, method: &str, g: &Value) -> Attempt {
        let a = &g[2];
        let b = &g[3];
        let matches = |name: &str| method.is_empty() || method == name;
        if matches("reflexivity") {
            if let Some(p) = self.reflexive(g)? {
                return Ok(Some(p));
            }
        }
        if matches("adding one")
            && g[0] == "<"
            && b[0] == "+"
            && b[2] == *a
            && b[3] == json!(["number", a[1], "1"])
        {
            return self.step(
                g,
                "lt_add_one",
                format!("_root_.lt_add_one {}", self.scalar(a)?),
                vec![],
            );
        }
        if g[0] == "≤" && a[1] == "ℕ" {
            if matches("nonnegativity of natural numbers") && a == &json!(["number", "ℕ", "0"]) {
                return self.step(g, "Nat.zero_le", "_root_.Nat.zero_le _".into(), vec![]);
            }
            if matches("monotonicity of the successor")
                && a[0] == "+"
                && b[0] == "+"
                && a[3] == json!(["number", "ℕ", "1"])
                && b[3] == a[3]
            {
                let predecessor = json!(["≤", "Prop", a[2], b[2]]);
                if let Some(p) = self.fact(&predecessor)? {
                    return self.step(
                        g,
                        "Nat.succ_le_succ",
                        format!("_root_.Nat.succ_le_succ {}", p.arg()),
                        vec![p],
                    );
                }
            }
        }
        Ok(None)
    }

    fn symmetry(&mut self, g: &Value) -> Attempt {
        if g[0] != "=" {
            return Ok(None);
        }
        let reverse = json!(["=", "Prop", g[3], g[2]]);
        let found = match self.fact(&reverse)? {
            Some(p) => Some(p),
            None => algebra::prove(self, "", &reverse)?.filter(|p| p.inputs.is_empty()),
        };
        let Some(p) = found else {
            self.blocked(&reverse);
            return Ok(None);
        };
        self.step(g, "Eq.symm", format!("_root_.Eq.symm {}", p.arg()), vec![p])
    }

    fn weaken(&mut self, g: &Value, op: &str) -> Attempt {
        if g[0] != "≤" {
            return Ok(None);
        }
        let Some(p) = self.premise(&json!([op, "Prop", g[2], g[3]]))? else {
            return Ok(None);
        };
        let rule = if op == "<" { "le_of_lt" } else { "le_of_eq" };
        self.step(g, rule, format!("_root_.{rule} {}", p.arg()), vec![p])
    }

    fn congruence(&mut self, g: &Value) -> Attempt {
        let (a, b) = (&g[2], &g[3]);
        if g[0] != "=" || a[0] != b[0] || !matches!(a[0].as_str(), Some("+" | "*" | "^ 2")) {
            return Ok(None);
        }
        let Some(left) = self.premise(&json!(["=", "Prop", a[2], b[2]]))? else {
            return Ok(None);
        };
        if a[0] == "^ 2" {
            let domain = match a[1].as_str() {
                Some(t) if mir::scalar_domain(t) => t,
                _ => return Err(SHAPE),
            };
            let term = format!(
                "_root_.congrArg (fun x : {domain} => x ^ (2 : ℕ)) {}",
                left.arg()
            );
            return self.step(g, "congrArg", term, vec![left]);
        }
        let Some(right) = self.premise(&json!(["=", "Prop", a[3], b[3]]))? else {
            return Ok(None);
        };
        congruent(self, g, left, right)
    }

    fn blocked(&mut self, g: &Value) {
        // A failed alternative explains search, never the falsity of
        // the premise. Do not retain inner goals under temporary binders.
        if self.active.len() == 1 && self.blocked_on.is_none() {
            self.blocked_on = Some(g.clone());
        }
    }

    fn premise(&mut self, g: &Value) -> Attempt {
        let proof = self.infer("", g)?;
        if proof.is_none() {
            self.blocked(g);
        }
        Ok(proof)
    }

    fn infer(&mut self, method: &str, g: &Value) -> Attempt {
        self.spend()?;
        if self.active.len() >= 8 {
            return Err("derive.depth");
        }
        if self
            .active
            .iter()
            .any(|(a, n)| a == g && *n == self.facts.len())
        {
            return Ok(None);
        }
        self.active.push((g.clone(), self.facts.len()));
        let result = self.select(method, g);
        self.active.pop();
        result
    }

    fn select(&mut self, method: &str, g: &Value) -> Attempt {
        if method.is_empty() {
            if !self.guided || self.active.len() != 1 {
                if let Some(found) = self.fact(g)? {
                    return Ok(Some(found));
                }
            }
            if let Some(proof) = logic::prove(self, g)? {
                return Ok(Some(proof));
            }
        }
        if !matches!(g[0].as_str(), Some("=" | "≤" | "<")) {
            return Ok(None);
        }
        if let Some(p) = self.direct(method, g)? {
            return Ok(Some(p));
        }
        match method {
            "symmetry" => self.symmetry(g),
            "transitivity" => chains::prove(self, g, true),
            "congruence" => self.congruence(g),
            "weakening a strict inequality" => self.weaken(g, "<"),
            "weakening equality to an inequality" => self.weaken(g, "="),
            "algebraic normalization" => normalize::prove(self, g),
            "" => {
                if let Some(p) = chains::prove(self, g, false)? {
                    return Ok(Some(p));
                }
                if let Some(p) = algebra::prove(self, "", g)? {
                    return Ok(Some(p));
                }
                if g[0] == "=" {
                    if let Some(p) = self.congruence(g)? {
                        return Ok(Some(p));
                    }
                    return normalize::prove(self, g);
                }
                Ok(None)
            }
            _ => algebra::prove(self, method, g),
        }
    }
}

fn congruent(engine: &mut Engine<'_>, g: &Value, left: Proof, right: Proof) -> Attempt {
    let head = match g[2][0].as_str() {
        Some("+") => "Add.add",
        Some("*") => "Mul.mul",
        _ => return Err(SHAPE),
    };
    let term = format!(
        "_root_.congr (_root_.congrArg _root_.{head} {}) {}",
        left.arg(),
        right.arg()
    );
    engine.step(g, "congr", term, vec![left, right])
}

/// Compile with bounded derivations. All generated terms remain candidates.
pub fn compile(source: &str, unit: &str, budget: u16) -> Value {
    plan::run(source, unit, budget, None, &mut None, |_| Vec::new())
}

/// Recompute all evidence from the supplied source and require kernel replay.
pub fn verify(worker: &mut Worker, source: &str, unit: &str, budget: u16) -> Value {
    verify_live(worker, source, unit, budget, &mut None, |_| Vec::new())
}

pub(crate) fn verify_live(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    budget: u16,
    checked: &mut Option<crate::worker::Reply>,
    unrepresented: fn(&Value) -> Vec<Value>,
) -> Value {
    plan::run(source, unit, budget, Some(worker), checked, unrepresented)
}

/// A checked application can suggest wording. Only replay of the complete
/// declaration can determine that the wording preserves its evidence.
pub(crate) fn phrase(head: &str) -> Option<&'static str> {
    Some(match head {
        "rfl" | "le_refl" => "reflexivity",
        "Eq.symm" => "symmetry",
        "Eq.trans" | "lt_trans" | "le_trans" | "lt_of_le_of_lt" | "lt_of_lt_of_le" => {
            "transitivity"
        }
        "congr" => "congruence",
        "congrArg" | "congrFun" => "algebraic normalization",
        "le_of_lt" => "weakening a strict inequality",
        "le_of_eq" => "weakening equality to an inequality",
        "lt_add_one" => "adding one",
        "Nat.zero_le" => "nonnegativity of natural numbers",
        "Nat.succ_le_succ" => "monotonicity of the successor",
        "Nat.cast_lt.mpr" | "Nat.cast_le.mpr" => "order preservation under the natural embedding",
        "Nat.cast_lt.mp" | "Nat.cast_le.mp" => "order reflection under the natural embedding",
        "Nat.cast_inj.mpr" => "equality preservation under the natural embedding",
        "Nat.cast_inj.mp" => "injectivity of the natural embedding",
        _ => return algebra::phrase(head),
    })
}
