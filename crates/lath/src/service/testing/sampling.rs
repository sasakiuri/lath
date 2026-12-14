//! Evidence for a closed refutation and for finite observations. The latter
//! can only certify the sampled values, even when every equality checks.
use super::super::{compare, diagnostics, repair, Fault};
use crate::{
    completion, mir,
    parser::{self, Ast},
    source::Kind,
    worker::Worker,
};
use serde::{de::DeserializeOwned, Deserialize};
use serde_json::{json, Value};

type Result<T> = std::result::Result<T, Fault>;

fn invalid() -> Fault {
    Fault::new("test.invalid", "Invalid natural arithmetic test case")
}

fn decode<T: DeserializeOwned>(case: &Value) -> Result<T> {
    if !case.is_object() {
        return Err(invalid());
    }
    serde_json::from_value(case.clone()).map_err(|e| Fault::new("test.invalid", e.to_string()))
}

// Accept one grammar production. In particular neither a second command nor
// a comment that hides the rest of a generated formula can enter a check.
fn expression(text: &str, production: &str) -> Result<Vec<Ast>> {
    if text.len() > 4096 {
        return Err(invalid());
    }
    let parsed = parser::parse(text, production).map_err(|_| invalid())?;
    if !parsed.complete
        || parsed.ast.is_empty()
        || parsed.ast.len() > 64
        || parsed.tokens.iter().any(|t| t.token.kind == Kind::Comment)
    {
        return Err(invalid());
    }
    Ok(parsed.ast)
}

fn name(node: &Ast) -> Result<&str> {
    node.value
        .as_deref()
        .filter(|s| node.kind == "name" && s.len() <= 128 && !mir::is_library(s))
        .ok_or_else(invalid)
}

// Interpret only the scalar operations of the declared natural fragment.
// The independent property oracle never receives these nodes.
enum Natural {
    Literal(u64),
    Input,
    Add(Box<Self>, Box<Self>),
    Mul(Box<Self>, Box<Self>),
    Square(Box<Self>),
}

impl Natural {
    fn read(nodes: &[Ast], index: usize, variable: &str, depth: usize) -> Result<Self> {
        if depth > 16 {
            return Err(invalid());
        }
        let node = &nodes[index];
        let child = |id| Self::read(nodes, id, variable, depth + 1).map(Box::new);
        let value = node.value.as_deref();
        match (node.kind.as_str(), &node.children[..]) {
            ("reference", []) if value == Some(variable) => Ok(Self::Input),
            ("number", []) => value
                .and_then(|n| n.parse().ok())
                .map(Self::Literal)
                .ok_or_else(invalid),
            ("annotate", &[body, ty]) if nodes[ty].value.as_deref() == Some("ℕ") => {
                Self::read(nodes, body, variable, depth + 1)
            }
            ("+", &[a, b]) => Ok(Self::Add(child(a)?, child(b)?)),
            ("*", &[a, b]) => Ok(Self::Mul(child(a)?, child(b)?)),
            ("^ 2", &[a]) => Ok(Self::Square(child(a)?)),
            _ => Err(invalid()),
        }
    }

    fn eval(&self, x: u64) -> Option<u64> {
        match self {
            Self::Literal(n) => Some(*n),
            Self::Input => Some(x),
            Self::Add(a, b) => a.eval(x)?.checked_add(b.eval(x)?),
            Self::Mul(a, b) => a.eval(x)?.checked_mul(b.eval(x)?),
            Self::Square(a) => a.eval(x)?.checked_pow(2),
        }
    }

    // The independent Lean reference uses a fresh binder, literal types and
    // explicit grouping. It never reads production MIR or generated Lean.
    fn render(&self, x: &str) -> String {
        match self {
            Self::Literal(n) => format!("({n} : ℕ)"),
            Self::Input => x.to_owned(),
            Self::Add(a, b) => format!("({} + {})", a.render(x), b.render(x)),
            Self::Mul(a, b) => format!("({} * {})", a.render(x), b.render(x)),
            Self::Square(a) => format!("({} ^ 2)", a.render(x)),
        }
    }
}

fn outcome(
    mut report: Value,
    source: String,
    passed: bool,
    expected: Value,
    observed: Value,
) -> Value {
    diagnostics::locate(&mut report, &source);
    let mut result = json!({"passed":passed,"expected":expected,"observed":observed,
        "diagnostics":report["diagnostics"],"evidence":{"source":source}});
    if report["state"] == "unavailable" {
        result["unavailable"] = json!(true);
    }
    result["evidence"]["report"] = report;
    result
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Counterexample {
    claim: String,
    witness: u64,
}

struct Refutation {
    source: String,
    lean: String,
    left: u64,
    right: u64,
}

impl Counterexample {
    fn refutation(&self) -> Result<Refutation> {
        let ast = expression(&self.claim, "formula")?;
        let root = ast.last().ok_or_else(invalid)?;
        let [variable, domain, body] = root.children[..] else {
            return Err(invalid());
        };
        let [equation] = ast[body].children[..] else {
            return Err(invalid());
        };
        let [a, b] = ast[equation].children[..] else {
            return Err(invalid());
        };
        let input = name(&ast[variable])?;
        if root.kind != "∀"
            || ast[domain].value.as_deref() != Some("ℕ")
            || ast[body].kind != "¬"
            || ast[equation].kind != "="
            || !ast.iter().any(|n| n.kind == "reference")
            || matches!(input, "atWitness" | "alleged" | "conflict" | "refutation")
            || self.claim.contains(['\r', '\n'])
        {
            return Err(invalid());
        }
        let a = Natural::read(&ast, a, input, 0)?;
        let b = Natural::read(&ast, b, input, 0)?;
        let equality = |v| format!("{} = {}", a.render(v), b.render(v));
        let witness = format!("({} : ℕ)", self.witness);
        let instance = equality(&witness);
        let claim = &self.claim;
        // Check the equation before assuming the universal claim. This proof
        // cannot depend on that claim. The final contradiction consumes both.
        let source = format!(
            "lemma atWitness\nshow {instance}\nproof\nby Lean rfl\nend\n\
             theorem refutation\nshow ¬({claim})\nproof\nassume alleged : {claim}\n\
             have conflict : ¬({instance}) by specialization alleged at {witness}\n\
             by contradiction conflict atWitness\nend\n"
        );
        let symbolic = equality("point");
        let lean = format!(
            "import Mathlib.Data.Real.Basic\n\nlemma atWitness : {instance} := rfl\n\
             theorem refutation : ¬(∀ point : ℕ, ¬({symbolic})) := by\n  intro alleged\n  exact alleged {witness} atWitness\n"
        );
        Ok(Refutation {
            source,
            lean,
            left: a.eval(self.witness).ok_or_else(invalid)?,
            right: b.eval(self.witness).ok_or_else(invalid)?,
        })
    }
}

pub(super) fn counterexample(worker: &mut Worker, case: &Value, budget: u16) -> Result<Value> {
    let test: Counterexample = decode(case)?;
    let Refutation {
        source,
        lean,
        left,
        right,
    } = test.refutation()?;
    let unit = "Counterexample.lath";
    let report = compare::against(worker, &source, unit, &lean, true, budget)?;
    let passed = left == right
        && report["statementPreserved"] == true
        && report["comparison"]["corresponds"] == true
        && report["comparison"]["differences"] == json!([])
        && report["emission"]["names"] == json!(["atWitness", "refutation"])
        && report["resolution"]["obligations"][1]["arguments"]
            == json!([["number", "ℕ", test.witness.to_string()]])
        && report["first"]["result"]["declarations"][1]["dependencies"]
            .as_array()
            .is_some_and(|deps| deps.iter().any(|d| d == "atWitness"))
        && repair::audited(&report, unit, &source).is_ok();
    let mut result = outcome(
        report,
        source,
        passed,
        json!({"claim":test.claim,"domain":"ℕ","witness":test.witness,"refuted":true}),
        json!({"witness":test.witness,"left":left,"right":right,"refuted":passed}),
    );
    result["evidence"]["lean"] = json!(lean);
    Ok(result)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Property {
    definition: String,
    generator: String,
    seed: u64,
    count: usize,
    upper: usize,
    coefficients: Vec<u64>,
}

// SplitMix64 uses wrapping operations by definition. Mathematical operations
// on sample values instead use checked arithmetic throughout.
fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let z = (*state ^ (*state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

impl Property {
    fn inputs(&self) -> Result<Vec<u64>> {
        if self.generator != "splitmix64-v1"
            || !(1..=32).contains(&self.count)
            || self.upper > 1023
            || self.count > self.upper + 1
            || !(1..=9).contains(&self.coefficients.len())
        {
            return Err(invalid());
        }
        // Partial Fisher–Yates shuffle, without replacement.
        let mut state = self.seed;
        let mut values: Vec<_> = (0..=self.upper as u64).collect();
        for i in 0..self.count {
            let offset = next(&mut state) % (values.len() - i) as u64;
            values.swap(i, i + offset as usize);
        }
        values.truncate(self.count);
        Ok(values)
    }

    fn function(&self) -> Result<(String, Natural)> {
        let ast = expression(&self.definition, "definition")?;
        let [label, body] = ast.last().ok_or_else(invalid)?.children[..] else {
            return Err(invalid());
        };
        let [parameter, value] = ast[body].children[..] else {
            return Err(invalid());
        };
        let [argument, domain] = ast[parameter].children[..] else {
            return Err(invalid());
        };
        let [term] = ast[value].children[..] else {
            return Err(invalid());
        };
        let function = name(&ast[label])?;
        let variable = name(&ast[argument])?;
        if ast[parameter].kind != "parameter"
            || ast[domain].value.as_deref() != Some("ℕ")
            || !matches!(ast[value].value.as_deref(), None | Some("ℕ"))
            || function == variable
            || function.starts_with("LathSample")
        {
            return Err(invalid());
        }
        Ok((function.to_owned(), Natural::read(&ast, term, variable, 0)?))
    }

    // A separate polynomial supplied by the test author, constant term first.
    fn oracle(&self, x: u64) -> Option<u64> {
        self.coefficients
            .iter()
            .rev()
            .try_fold(0u64, |acc, c| acc.checked_mul(x)?.checked_add(*c))
    }
}

pub(super) fn property(worker: &mut Worker, case: &Value, budget: u16) -> Result<Value> {
    let test: Property = decode(case)?;
    let inputs = test.inputs()?;
    let (function, term) = test.function()?;
    let mut source = format!("{}\n", test.definition);
    let mut names = vec![function.clone()];
    let mut expected = Vec::new();
    let mut observed = Vec::new();
    let mut disagreements = Vec::new();
    for (i, x) in inputs.iter().enumerate() {
        let wanted = test.oracle(*x).ok_or_else(invalid)?;
        let actual = term.eval(*x).ok_or_else(invalid)?;
        expected.push(json!({"input":x,"value":wanted}));
        observed.push(json!({"input":x,"value":actual}));
        if wanted != actual {
            disagreements.push(json!({"input":x,"expected":wanted,"actual":actual}));
        }
        // Even the reported disagreeing values must be checked against the
        // original definition. No inference about other arguments is made.
        let name = format!("LathSample{i}");
        source.push_str(&format!(
            "lemma {name}\nshow {function} ({x} : ℕ) = ({actual} : ℕ)\nproof\nby Lean rfl\nend\n"
        ));
        names.push(name);
    }
    let unit = "Property.lath";
    let report = completion::verify(worker, &source, unit, budget);
    let checked = report["emission"]["names"] == json!(names)
        && repair::audited(&report, unit, &source).is_ok();
    Ok(outcome(
        report,
        source,
        checked && disagreements.is_empty(),
        json!({"generator":test.generator,"seed":test.seed,"count":test.count,
            "upper":test.upper,"coefficients":test.coefficients,"samples":expected}),
        json!({"scope":"finite","verified":false,"samples":observed,
            "samplesChecked":checked,"disagreements":disagreements}),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn polynomial() -> Value {
        json!({"definition":"define f(n : ℕ) : ℕ = n * n + 1", "coefficients":[1,0,1],
               "generator":"splitmix64-v1","seed":42,"upper":7,"count":4})
    }

    fn claim(witness: u64) -> Value {
        json!({"claim":"∀ n : ℕ, ¬(n * n + 1 = 10)","witness":witness})
    }

    #[test]
    fn strict_cases() {
        for bad in [
            json!(["∀ n : ℕ, ¬(n = 3)", 3]),
            json!({"witness":3}),
            json!({"claim":"∀ n : ℕ, ¬(n = 3)","witness":3,"verified":true}),
            json!({"claim":"∀ n : ℕ, ¬(n = 3)","witness":3.0}),
            json!({"claim":"∀ n : ℕ, ¬(n = 3)","witness":false}),
        ] {
            assert!(decode::<Counterexample>(&bad).is_err());
        }
        for bad in [
            "∃ n : ℕ, ¬(n = 3)",
            "∀ n : ℝ, ¬(n = 3)",
            "∀ n : ℕ, ¬(n = (3 : ℝ))",
            "∀ n : ℕ, ¬(k = 3)",
            "∀ n : ℕ, ¬(3 = 3)",
            "∀ n : ℕ, n = 3",
            "∀ n : ℕ, ¬(n = 3) -- hidden",
            "∀ n : ℕ, ¬(n = 3)\nproof\nby ?omitted\nend",
        ] {
            let input = Counterexample {
                claim: bad.into(),
                witness: 3,
            };
            assert!(input.refutation().is_err(), "{bad}");
        }
        for bad in [
            "define f(x : ℝ) = x",
            "define f(x : ℕ) : ℝ = (↑x : ℝ)",
            "define f(x : ℕ) = g x",
            "define f(x : ℕ) = x\naxiom extra\nshow ⊥\nend",
            "define f(x : ℕ) = x -- hidden",
        ] {
            let mut input: Property = decode(&polynomial()).unwrap();
            input.definition = bad.into();
            assert!(input.function().is_err(), "{bad}");
        }
        for (field, value) in [
            ("generator", json!("unknown")),
            ("count", json!(0)),
            ("count", json!(9)),
            ("count", json!(33)),
            ("upper", json!(1024)),
            ("coefficients", json!([])),
            ("coefficients", json!([1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
            ("coefficients", json!([-1])),
            ("seed", json!(true)),
            ("skip", json!(true)),
        ] {
            let mut input = polynomial();
            input[field] = value;
            assert!(decode::<Property>(&input)
                .and_then(|case| case.inputs())
                .is_err());
        }
    }

    #[test]
    fn independent_samples() {
        let mut test: Property = decode(&polynomial()).unwrap();
        assert_eq!(test.inputs().unwrap(), [5, 6, 2, 7]);
        test.count = 8;
        test.seed = u64::MAX;
        assert_eq!(test.inputs().unwrap(), [0, 2, 3, 5, 6, 4, 7, 1]);
        test.seed = 0;
        assert_eq!(test.inputs().unwrap(), [7, 2, 3, 0, 1, 5, 4, 6]);
        let (_, term) = test.function().unwrap();
        assert_eq!(term.eval(5), Some(26));
        assert_eq!(test.oracle(5), Some(26));
        test.coefficients = vec![1, 2, 3];
        assert_eq!(test.oracle(5), Some(86));
        assert_eq!(term.eval(5), Some(26));
        assert_eq!(test.oracle(u64::MAX), None);
        assert_eq!(term.eval(u64::MAX), None);
        test.definition = "define shift(k : ℕ) = (k + 1) ^ 2".into();
        assert_eq!(test.function().unwrap().1.eval(7), Some(64));
    }

    #[test]
    fn witness_scope() {
        for w in [3, 4] {
            let test: Counterexample = decode(&claim(w)).unwrap();
            let proof = test.refutation().unwrap();
            assert_eq!((proof.left, proof.right), (w * w + 1, 10));
            crate::lean_import::inspect(&proof.lean).unwrap();
            let r = completion::inspect(&proof.source, "Counterexample.lath", 512);
            assert_eq!(r["state"], "pending", "{}", r["diagnostics"]);
            let entries = r["resolution"]["obligations"].as_array().unwrap();
            assert_eq!(entries.len(), 3);
            assert_eq!(entries[0]["premises"], json!({}));
            assert_eq!(
                entries[1]["arguments"],
                json!([["number", "ℕ", w.to_string()]])
            );
            assert_eq!(entries[2]["name"], "contradiction conflict atWitness");
            assert_eq!(entries[2]["goal"], json!(["⊥", "Prop"]));
            assert_eq!(r["verified"], false);
        }
    }

    #[cfg(feature = "qualification")]
    #[test]
    fn checked_samples() {
        let mut worker = Worker::start_provisioned(std::time::Duration::from_secs(120)).unwrap();
        for (case, expected) in [
            (claim(3), true),
            (claim(4), false),
            (json!({"claim":"∀ n : ℕ, ¬(n = 3)","witness":3}), true),
        ] {
            let r = counterexample(&mut worker, &case, 512).unwrap();
            assert_eq!(
                r["passed"], expected,
                "{} {} {}",
                r["observed"], r["diagnostics"], r["evidence"]["report"]["state"]
            );
            assert_eq!(r["observed"]["refuted"], expected);
            assert_ne!(r["unavailable"], true);
            if expected {
                assert_eq!(r["evidence"]["report"]["comparison"]["corresponds"], true);
            }
        }
        for expected in [true, false] {
            let mut case = polynomial();
            if !expected {
                case["coefficients"] = json!([1, 2, 1]);
            }
            let r = property(&mut worker, &case, 512).unwrap();
            assert_eq!(
                r["passed"], expected,
                "{} {}",
                r["observed"], r["diagnostics"]
            );
            assert_eq!(r["observed"]["verified"], false);
            assert_eq!(r["observed"]["samplesChecked"], true);
            assert_eq!(r["observed"]["samples"][0], json!({"input":5,"value":26}));
            assert_eq!(
                r["observed"]["disagreements"].as_array().unwrap().len(),
                if expected { 0 } else { 4 }
            );
        }
    }
}
