//! Live isolation control. Only the fixed cases below supply Lean text.

use crate::worker::Worker;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Duration;

const VALUE: &str = "isolatedValue";
const FACT: &str = "isolatedFact";
const HELPER: &str = "isolatedValue._proof_1";
const DEADLINE: Duration = Duration::from_secs(180);

fn request(index: usize) -> Value {
    let n = index / 10 + 2;
    let def = format!("noncomputable def {VALUE} : Nat := {n}");
    let thm = format!("theorem {FACT} : {VALUE} = {n} := rfl");
    let escaped = format!("escaped{n}");
    let (body, names) = match index % 10 {
        0 => (
            format!("{def}\n{thm}\ntheorem downstream : {VALUE} = {n} := {FACT}"),
            json!([VALUE, FACT, "downstream"]),
        ),
        1 => (
            format!("theorem {escaped} : {VALUE} = {n} := {FACT}"),
            json!([escaped]),
        ),
        2 => (
            format!("{def}\ntheorem {FACT} : False := True.intro"),
            json!([VALUE, FACT]),
        ),
        3 => (format!("def {escaped} : Nat := {VALUE}"), json!([escaped])),
        4 => (
            format!("theorem {FACT} (p{n} : Prop) : p{n} = p{n} := propext Iff.rfl"),
            json!([FACT]),
        ),
        // Repeat the identical source in case 9 with the correct order.
        5 => (format!("{def}\n{thm}"), json!([FACT, VALUE])),
        6 => (
            format!("noncomputable def {VALUE} (x : ℝ) : ℝ := {n} * x"),
            json!([VALUE]),
        ),
        7 => (
            format!("noncomputable def {escaped} := {HELPER}"),
            json!([escaped]),
        ),
        8 => (
            format!("theorem {FACT} : True := True.intro\n{def}"),
            json!([FACT, VALUE]),
        ),
        9 => (format!("{def}\n{thm}"), json!([VALUE, FACT])),
        _ => unreachable!(),
    };
    json!({"version":2, "method":"verify", "params":{
        "code":format!("import Mathlib.Data.Real.Basic\n{body}\n"),
        "names":names, "expand":names, "closure":1
    }})
}

fn check(index: usize, result: &Value) {
    let case = index % 10;
    let failures: &[&str] = match case {
        1 => &[
            "unknown identifier 'isolatedValue'",
            "unknown identifier 'isolatedFact'",
        ],
        2 => &["type mismatch"],
        3 => &["unknown identifier 'isolatedValue'"],
        5 => &["The ordered declarations differ from the request"],
        7 => &["unknown identifier 'isolatedValue._proof_1'"],
        _ => &[],
    };
    if !failures.is_empty() {
        let status = if case == 5 {
            "audit_failed"
        } else {
            "rejected"
        };
        assert_eq!(result["status"], status, "request {index}");
        let issues = result["diagnostics"].as_array().unwrap();
        assert_eq!(issues.len(), failures.len(), "request {index}");
        for (issue, message) in issues.iter().zip(failures) {
            assert_eq!(issue["severity"], "error");
            assert!(
                issue["message"].as_str().unwrap().starts_with(message),
                "{issue}"
            );
        }
        assert!(result.get("declarations").is_none() && result.get("closure").is_none());
        return;
    }

    assert_eq!(
        result["status"], "accepted",
        "request {index}: {}",
        result["diagnostics"]
    );
    assert_eq!(result["diagnostics"], json!([]));
    let closure = result["closure"].as_array().unwrap();
    let entry = |name: &str| closure.iter().find(|row| row["name"] == name).unwrap();
    let has_edge = |from: &str, to: &str| {
        entry(from)["dependencies"]
            .as_array()
            .unwrap()
            .iter()
            .any(|name| name == to)
    };
    let declarations = result["declarations"].as_array().unwrap();
    for decl in declarations {
        let name = decl["name"].as_str().unwrap();
        let kind = if name == VALUE { "def" } else { "theorem" };
        assert_eq!(decl["kind"], kind);
        assert_eq!(entry(name)["kind"], kind);
        assert_eq!(result["unapproved"][name], json!([]));
        let axioms = match case {
            4 => json!(["propext"]),
            6 => json!(["Classical.choice", "Quot.sound", "propext"]),
            _ => json!([]),
        };
        assert_eq!(decl["axioms"], axioms);
        for axiom in axioms.as_array().unwrap() {
            assert_eq!(entry(axiom.as_str().unwrap())["kind"], "axiom");
        }
        if name == VALUE {
            // Reusing the same name with a different numeral must change the body.
            let literal = (index / 10 + 2).to_string();
            let body = decl["bodyExpr"]["nodes"].as_array().unwrap();
            assert!(body
                .iter()
                .any(|node| node["kind"] == "nat" && node["value"] == literal));
        }
    }
    if case == 6 {
        assert_eq!(result["auxiliaries"], json!([HELPER]));
        assert_eq!(result["auxiliaryEvidence"][0]["owner"], VALUE);
        assert!(has_edge(VALUE, HELPER) && has_edge(HELPER, "Nat.AtLeastTwo"));
    } else {
        assert_eq!(result["auxiliaries"], json!([]));
        assert!(!closure.iter().any(|row| row["name"] == HELPER));
    }
    match case {
        0 => assert!(has_edge("downstream", FACT) && has_edge(FACT, VALUE)),
        4 => assert!(has_edge(FACT, "propext")),
        8 => assert!(has_edge(FACT, "True.intro") && !has_edge(FACT, VALUE)),
        9 => assert!(has_edge(FACT, VALUE)),
        _ => (),
    }
}

fn run(worker: &mut Worker, index: usize, input: &Value) -> Vec<u8> {
    let reply = worker
        .verify_generated(input.clone(), false)
        .unwrap_or_else(|err| panic!("request {index}: {err:?}"));
    assert_eq!(reply.request["params"], input["params"]);
    let mut result = reply.result;
    check(index, &result);
    // Keep every graph, edge, diagnostic, expansion and array position.
    result.as_object_mut().unwrap().remove("timingsNs");
    serde_json::to_vec(&result).unwrap()
}

#[test]
fn serial_replay() {
    let inputs: Vec<_> = (0..100).map(request).collect();
    assert_eq!(
        inputs
            .iter()
            .map(Value::to_string)
            .collect::<BTreeSet<_>>()
            .len(),
        100
    );
    let mut reference = BTreeMap::new();
    {
        // All attempts to use a previous declaration precede every definition
        // in the reference process. Each family sees numerals in reverse order.
        let mut worker = Worker::start(DEADLINE).unwrap();
        for case in [1, 3, 7, 2, 5, 0, 4, 6, 8, 9] {
            for round in (0..10).rev() {
                let index = 10 * round + case;
                let record = run(&mut worker, index, &inputs[index]);
                assert!(reference.insert(index, record).is_none());
            }
        }
    }
    assert_eq!(reference.len(), 100);
    // In this process the same attempts immediately follow a successful
    // theorem, a partially elaborated failure and a lifted proof respectively.
    let mut worker = Worker::start(DEADLINE).unwrap();
    for (index, input) in inputs.iter().enumerate() {
        let actual = run(&mut worker, index, input);
        assert!(
            actual == reference[&index],
            "history changed request {index}"
        );
    }
    println!("K03 serial 100 matched");
}
