//! Associate each generated proof with one source step. No deserialization
//! path exists from a saved trace or a proposed edit to the emitted program.
use super::*;
use crate::{explicit::emit::Derived, Error};
use std::collections::HashMap;

fn flatten(proof: &Proof, rows: &mut Vec<Value>) -> usize {
    let inputs: Vec<_> = proof.inputs.iter().map(|p| flatten(p, rows)).collect();
    let index = rows.len();
    rows.push(
        json!({"goal":proof.goal,"rule":proof.rule,"term":proof.term,
                    "source":proof.source,"inputs":inputs}),
    );
    index
}

pub(super) fn engine<'a>(
    r: &'a Value,
    o: &Value,
    budget: usize,
) -> Result<Engine<'a>, &'static str> {
    let mut e = Engine {
        names: BTreeMap::new(),
        facts: vec![],
        guided: false,
        remaining: budget,
        space: MAX_BYTES,
        active: vec![],
        blocked_on: None,
    };
    let nodes = r["mir"]["nodes"].as_array().ok_or(SHAPE)?;
    for n in nodes
        .iter()
        .filter(|n| n["kind"] == "binder" || n["kind"] == "declaration")
    {
        if let Ok(name) = target_mir::name(n) {
            e.names.insert(n["id"].as_str().ok_or(SHAPE)?, name);
        }
    }
    for key in o["context"].as_array().ok_or(SHAPE)? {
        let id = key.as_str().ok_or(SHAPE)?;
        if let Some(p) = o["premises"].get(id) {
            let goal = mir::reduce(&r["mir"], p)?;
            e.charge(goal.to_string().len())?;
            let name = e.names.get(id).ok_or(SHAPE)?;
            e.facts.push(Proof::from_fact(goal, name, id));
        }
    }
    Ok(e)
}

fn since(e: &mut Engine<'_>, g: &Value, mut supplied: Proof, step: &str) -> Attempt {
    // Preserve the written premise even when a shorter proof exists.
    // It must be a real input to the selected derivation.
    supplied.source = Some(step.to_owned());
    e.facts.insert(0, supplied);
    e.guided = true;
    for method in [
        "adding a positive quantity",
        "adding a nonnegative quantity",
        "monotonicity of addition",
        "strict monotonicity of addition",
        "multiplication by a positive quantity",
        "multiplication by a nonnegative quantity",
        "positivity of a sum",
        "positivity of a product",
        "nonnegativity of a sum",
        "nonnegativity of a product",
        "monotonicity of the successor",
        "order preservation under the natural embedding",
        "order reflection under the natural embedding",
        "equality preservation under the natural embedding",
        "injectivity of the natural embedding",
        "transitivity",
        "symmetry",
        "weakening a strict inequality",
        "weakening equality to an inequality",
        "congruence",
        "",
    ] {
        if let Some(p) = e.infer(method, g)? {
            if p.inputs.iter().any(|q| q.source.as_deref() == Some(step)) {
                return Ok(Some(p));
            }
        }
    }
    Ok(None)
}

struct Plan {
    budget: usize,
    trace: Vec<Value>,
    cause: Option<&'static str>,
    offset: usize,
}

impl Plan {
    fn terms(&mut self, r: &Value) -> Result<HashMap<String, Derived>, &'static str> {
        if self.budget > 4096 {
            return Err("derive.budget");
        }
        let mut terms = HashMap::new();
        let mut premise = None;
        let mut space = 16 * MAX_BYTES;
        for o in r["obligations"].as_array().ok_or(SHAPE)? {
            let step = o["step"].as_str().ok_or(SHAPE)?;
            let node = o["reason"].as_str().unwrap_or(step);
            let row = r["mir"]["nodes"]
                .as_array()
                .ok_or(SHAPE)?
                .iter()
                .find(|n| n["id"] == node)
                .ok_or(SHAPE)?;
            let form = row["form"].as_str().ok_or(SHAPE)?;
            let name = o["name"].as_str().ok_or(SHAPE)?;
            let method = match form {
                "method" => name,
                "conclusion" | "since" | "automatic" => "",
                "logic" | "scalar" | "replacement" | "explicit" | "application" => continue,
                _ => return Err(SHAPE),
            };
            self.offset = r["mir"]["syntax"]
                .as_array()
                .ok_or(SHAPE)?
                .iter()
                .find(|n| n["id"] == row["origin"])
                .and_then(|n| n["span"][0].as_u64())
                .ok_or(SHAPE)? as usize;
            let mut e = engine(r, o, self.budget)?;
            let goal = mir::reduce(&r["mir"], &o["goal"])?;
            let result = if name == "since" && form == "since" {
                let (owner, subproof, remaining) = premise.take().ok_or(SHAPE)?;
                if step != owner {
                    return Err(SHAPE);
                }
                e.remaining = remaining;
                since(&mut e, &goal, subproof, step)
            } else {
                if premise.is_some() {
                    return Err(SHAPE);
                }
                e.infer(method, &goal)
            };
            let mut rows = Vec::new();
            let mut entry = json!({"step":step,"reason":o["reason"],"name":name,"goal":o["goal"],
              "reduced":goal,"work":self.budget-e.remaining,"budget":self.budget});
            let proof = match result {
                Ok(Some(p)) if mir::alpha(&goal, &p.goal) => p,
                other => {
                    let code = match other {
                        Err(c) => c,
                        Ok(None) => "derive.unresolved",
                        Ok(Some(_)) => SHAPE,
                    };
                    entry["error"] = json!(code);
                    if code == "derive.unresolved" {
                        entry["blockedOn"] = e.blocked_on.unwrap_or(Value::Null);
                    }
                    self.trace.push(entry);
                    return Err(code);
                }
            };
            let root = flatten(&proof, &mut rows);
            entry["links"] = Value::Array(rows);
            entry["root"] = json!(root);
            space = space.checked_sub(entry.to_string().len()).ok_or(LIMIT)?;
            self.trace.push(entry);
            if name == "premise" && form == "since" {
                premise = Some((step, proof, e.remaining));
            } else {
                // Match the reference's explicit, single-link calculation.
                // A bare term can infer different instance arguments.
                let comparison = match (goal[0].as_str(), goal[2][1].as_str()) {
                    (Some(op @ ("=" | "<" | "≤")), Some("ℕ" | "ℝ" | "ℚ")) => {
                        Some(normalize::comparison(&e, &goal, op)?)
                    }
                    _ => None,
                };
                let candidate = Derived {
                    comparison,
                    term: proof.term,
                };
                if terms.insert(step.to_owned(), candidate).is_some() {
                    return Err(SHAPE);
                }
            }
        }
        if premise.is_some() {
            return Err(SHAPE);
        }
        Ok(terms)
    }
}

pub(super) fn run(
    source: &str,
    unit: &str,
    budget: u16,
    worker: Option<&mut Worker>,
    checked: &mut Option<crate::worker::Reply>,
    unrepresented: fn(&Value) -> Vec<Value>,
) -> Value {
    let mut plan = Plan {
        budget: budget.into(),
        trace: vec![],
        cause: None,
        offset: 0,
    };
    let emit = |resolution: &Value| {
        let terms = plan.terms(resolution).map_err(|code| {
            plan.cause = Some(code);
            Error::new(plan.offset, code)
        })?;
        explicit::emit::with_terms(resolution, &terms)
    };
    let mut report = match worker {
        Some(w) => explicit::check(w, source, unit, emit, checked, unrepresented),
        None => explicit::compile_with(source, unit, emit),
    };
    report["derivations"] = Value::Array(plan.trace);
    if let Some(code) = plan.cause {
        report["diagnostics"][0]["code"] = json!(code);
    }
    report
}
