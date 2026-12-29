//! Synthetic graphs and compiler spellings can exercise the inspector.
//! None can supply a live reply, a successful replay or a conversion verdict.

use crate::conversion::natural::{choose, explicit_reason, summarize};
use serde_json::{json, Value};
use std::collections::HashSet;

fn fixture() -> (Value, Value) {
    let binder = "Lean.BinderInfo.default";
    let row = json!({
        "name":"selected","kind":"theorem","type":"test graph","levelParams":[],
        "imports":["Mathlib.Data.Real.Basic"],"instances":{"typeExpr":[],"bodyExpr":[3]},
        "dependencies":["Eq.symm","P"],"axioms":[],
        "typeExpr":{"root":0,"nodes":[{"kind":"const","name":"P","levels":[]}]},
        "bodyExpr":{"root":7,"nodes":[
            {"kind":"const","name":"P","levels":[]},
            {"kind":"const","name":"Eq.symm","levels":[]},
            {"kind":"bvar","index":1},
            {"kind":"app","function":1,"argument":0,"binderInfo":"Lean.BinderInfo.instImplicit"},
            {"kind":"app","function":3,"argument":2,"binderInfo":binder},
            {"kind":"lambda","domain":0,"body":4,"name":"k","binderInfo":binder},
            {"kind":"lambda","domain":0,"body":5,"name":"h","binderInfo":binder},
            {"kind":"lambda","domain":0,"body":6,"name":"x","binderInfo":binder}
        ]}
    });
    let layout =
        json!({"parameters":[{"names":["x"],"premise":false},{"names":["h","k"],"premise":true}]});
    (row, layout)
}

fn view(row: &Value, layout: &Value) -> Value {
    summarize(row, layout, &mut 100_000).unwrap()
}

#[test]
fn evidence_limits_apply_to_each_proof_and_their_sum() {
    use crate::conversion::natural::summarize_within;
    let (row, layout) = fixture();
    let mut remaining = 100_000;
    summarize(&row, &layout, &mut remaining).unwrap();
    let cost = 100_000 - remaining;
    let mut document = 2 * cost;
    assert!(summarize_within(&row, &layout, &mut document, cost - 1).is_none());
    for expected in [cost, 0] {
        assert_eq!(
            summarize_within(&row, &layout, &mut document, cost).unwrap(),
            view(&row, &layout)
        );
        assert_eq!(document, expected);
    }
    document = cost - 1;
    assert!(summarize_within(&row, &layout, &mut document, cost).is_none());
}

#[test]
fn scoped_applications() {
    let (mut row, layout) = fixture();
    for (offset, name, binder) in [(1, "h", 6), (0, "k", 5)] {
        row["bodyExpr"]["nodes"][2]["index"] = json!(offset);
        let result = view(&row, &layout);
        let app = &result["applications"][0];
        assert_eq!(app["constant"], "Eq.symm");
        assert_eq!(app["head"], 1);
        assert_eq!(app["function"], 3);
        assert_eq!(app["argument"], 2);
        assert_eq!(
            result["applications"][1]["binderInfo"],
            "Lean.BinderInfo.instImplicit"
        );
        let selected = &result["premises"][0];
        assert_eq!(selected["binder"], binder);
        assert_eq!(selected["name"], name);
        assert_eq!(selected["path"], "bodyExpr.body.body.body.argument");
    }
    // A shared bvar can be used under two different lambdas.
    row["bodyExpr"]["nodes"][3]["argument"] = json!(2);
    row["bodyExpr"]["nodes"][5]["domain"] = json!(2);
    let result = view(&row, &layout);
    let premises = result["premises"].as_array().unwrap();
    assert!(premises.iter().any(|p| p["binder"] == 6));
    assert!(premises.iter().any(|p| p["binder"] == 5));

    let mut used = HashSet::new();
    let step = json!({"kind":"link","span":[0,1]});
    let first = choose(&result, &step, 1, "k", &mut used);
    let second = choose(&result, &step, 2, "k", &mut used);
    assert!(first["path"].is_string() && second["path"].is_string());
    assert_ne!(first["path"], second["path"]);

    let mut used = HashSet::new();
    let outer = choose(&result, &step, 1, "Lean Eq.symm k", &mut used);
    let unrelated = choose(&result, &step, 2, "k", &mut used);
    assert!(outer["path"].is_string());
    assert!(unrelated["path"].is_null());
    assert_eq!(unrelated["class"], "unsupported");
}

#[test]
fn missing_evidence() {
    let (row, layout) = fixture();
    for field in [
        "bodyExpr",
        "typeExpr",
        "instances",
        "imports",
        "levelParams",
        "axioms",
        "dependencies",
    ] {
        let mut damaged = row.clone();
        damaged.as_object_mut().unwrap().remove(field);
        assert!(
            summarize(&damaged, &layout, &mut 100_000).is_none(),
            "{field}"
        );
    }
    for (path, change) in [
        ("/bodyExpr/nodes/4/function", json!(4)),
        ("/bodyExpr/nodes/2/index", json!(3)),
        ("/instances/bodyExpr", json!([])),
        ("/dependencies", json!(["P"])),
    ] {
        let mut damaged = row.clone();
        *damaged.pointer_mut(path).unwrap() = change;
        assert!(
            summarize(&damaged, &layout, &mut 100_000).is_none(),
            "{path}"
        );
    }
    assert!(summarize(&row, &layout, &mut 1).is_none());
}

#[test]
fn have_evidence_precedes_the_continuation_and_uses_its_actual_binder() {
    let implicit = "Lean.BinderInfo.implicit";
    let explicit = "Lean.BinderInfo.default";
    let (mut row, _) = fixture();
    row["dependencies"] = json!(["P", "letFun"]);
    row["instances"]["bodyExpr"] = json!([]);
    // Both lambdas are called rev. They even share the same bvar node.
    // The motive and the value are outside the continuation's scope.
    row["bodyExpr"] = json!({"root":10,"nodes":[
        {"kind":"const","name":"P","levels":[]},
        {"kind":"const","name":"letFun","levels":[]},
        {"kind":"bvar","index":0},
        {"kind":"app","function":1,"argument":0,"binderInfo":implicit},
        {"kind":"lambda","domain":0,"body":2,"name":"rev","binderInfo":explicit},
        {"kind":"app","function":3,"argument":4,"binderInfo":implicit},
        {"kind":"app","function":5,"argument":2,"binderInfo":explicit},
        {"kind":"lambda","domain":0,"body":2,"name":"rev","binderInfo":explicit},
        {"kind":"app","function":6,"argument":7,"binderInfo":explicit},
        {"kind":"lambda","domain":0,"body":8,"name":"h","binderInfo":explicit},
        {"kind":"lambda","domain":0,"body":9,"name":"x","binderInfo":explicit}
    ]});
    let mut layout = json!({"parameters":[{"names":["x"],"premise":false},
        {"names":["h"],"premise":true}],"steps":[
        {"kind":"have","span":[3,21],"words":["have","rev",":","P",":=","h"]},
        {"kind":"exact","span":[24,33],"words":["exact","rev"]}
    ]});
    let summary = view(&row, &layout);
    let bindings = &summary["bindings"];
    assert!(bindings[2].get("fact").is_none());
    assert_eq!(bindings[3]["node"], 7);
    assert_eq!(
        bindings[3]["fact"],
        json!({"step":0,"span":[3,21],
        "valuePath":"bodyExpr.body.body.function.argument"})
    );
    assert_eq!(summary["premises"][0]["binder"], 9);
    assert!(summary["premises"][0].get("factStep").is_none());
    assert!(summary["uses"][0].get("factStep").is_none());
    assert_eq!(summary["uses"][2]["factStep"], 0);
    assert_eq!(summary["uses"][2]["binder"], 7);

    let mut used = HashSet::new();
    let fact = choose(&summary, &layout["steps"][0], 0, "h", &mut used);
    assert_eq!(fact["path"], bindings[3]["fact"]["valuePath"]);
    let finish = choose(&summary, &layout["steps"][1], 1, "rev", &mut used);
    assert_eq!(finish["locals"][0]["binder"], 7);
    assert_eq!(finish["locals"][0]["factStep"], 0);
    assert_eq!(finish["path"], "bodyExpr.body.body.argument.body");

    layout["steps"][0]["words"][1] = json!("unrelated");
    assert!(summarize(&row, &layout, &mut 100_000).is_none());
    layout["steps"][0]["words"][1] = json!("rev");
    row["bodyExpr"]["nodes"][7]["name"] = json!("different");
    assert!(summarize(&row, &layout, &mut 100_000).is_none());
}

#[test]
fn substitution_tracks_the_enclosing_local_equality() {
    let (row, layout) = fixture();
    let mut summary = view(&row, &layout);
    let step = json!({"kind":"link","span":[0,1]});
    let read = |s: &Value| {
        choose(
            s,
            &step,
            1,
            "substitution using h at occurrence 1",
            &mut HashSet::new(),
        )
    };
    summary["applications"][0]["constant"] = json!("Eq.mpr");
    summary["bindings"][1]["domainHead"] = json!("Eq");
    summary["bindings"][1]["premise"] = json!(false);
    summary["premises"] = json!([]);
    let decision = read(&summary);
    assert_eq!(decision["class"], "natural");
    assert_eq!(decision["locals"][0]["binder"], 6);
    assert_eq!(decision["locals"][0]["index"], 1);
    for (field, value) in [
        ("domainHead", json!("Not")),
        ("node", json!(5)),
        ("path", json!("bodyExpr.body.function")),
    ] {
        let mut other = summary.clone();
        other["bindings"][1][field] = value;
        assert_eq!(read(&other)["fallback"], "reading.premise");
    }
}

#[test]
fn readings_and_fallback() {
    let (row, layout) = fixture();
    let mut summary = view(&row, &layout);
    let step = json!({"kind":"direct","span":[32,42]});
    let read = |summary: &Value, term: &str| choose(summary, &step, 0, term, &mut HashSet::new());
    let proposal = read(&summary, "Lean Eq.symm h");
    assert_eq!(proposal["candidate"], "symmetry");
    assert_eq!(proposal["path"], "bodyExpr.body.body.body");
    assert_eq!(proposal["span"], json!([32, 42]));
    assert_eq!(proposal["premises"][0]["binder"], 6);
    let absent = read(&summary, "k");
    assert_eq!(absent["class"], "unsupported");
    assert_eq!(absent["fallback"], "reading.premise");
    let changed = read(&summary, "Lean Eq.symm k");
    assert_eq!(changed["class"], "structured");
    assert_eq!(changed["fallback"], "reading.premise");
    let nested = read(&summary, "Lean Eq.symm ( Eq.symm h )");
    assert_eq!(nested["class"], "structured");
    assert_eq!(nested["fallback"], "reading.nested_application");
    summary["applications"] = json!([]);
    let missing = read(&summary, "Lean Eq.symm h");
    assert_eq!(missing["candidate"], "Lean Eq.symm h");
    assert_eq!(missing["fallback"], "reading.no_application");

    // A theorem occurring elsewhere must not authorize this composition.
    let transitivity = "Lean Eq.trans ( add_zero x ) ( Eq.symm ( add_zero y ) )";
    summary["applications"] = json!([
        {"constant":"Eq.trans","path":"bodyExpr.body"},
        {"constant":"add_zero","path":"bodyExpr.domain"}
    ]);
    let premise = summary["premises"].take();
    summary["premises"] = json!([]);
    let unrelated = read(&summary, transitivity);
    assert_eq!(unrelated["candidate"], "transitivity");
    summary["applications"][1]["path"] = json!("bodyExpr.body.argument");
    let normalization = read(&summary, transitivity);
    assert_eq!(normalization["candidate"], "algebraic normalization");
    summary["premises"] = premise;
    let using_local = read(&summary, "Lean Eq.trans ( add_zero x ) h");
    assert_eq!(using_local["candidate"], "transitivity");

    summary["applications"] = json!([
        {"constant":"Iff.mp","path":"bodyExpr.body"},
        {"constant":"Nat.cast_lt","path":"bodyExpr.body.function.argument"}
    ]);
    let reflection = read(&summary, "Lean Nat.cast_lt.mp p");
    assert_eq!(
        reflection["candidate"],
        "order reflection under the natural embedding"
    );
    let wrong = read(&summary, "Lean Nat.cast_le.mp p");
    assert_eq!(wrong["fallback"], "reading.no_application");
    spelling_controls();
}

fn spelling_controls() {
    let grouped = explicit_reason("Lean congr ( congrArg Add.add sameInput ) rfl".into());
    assert_eq!(grouped, "Lean congr ( congrArg Add.add sameInput ) ( rfl )");
    assert_eq!(explicit_reason(grouped.clone()), grouped);
    assert_eq!(explicit_reason("Lean rfl".into()), "Lean rfl");

    // These synthetic request copies exercise only the spelling helper.
    // There is no Reply and no conversion result.
    let emit = |source: &str| {
        let mut result = crate::explicit::compile(source, "spelling");
        assert_eq!(result["state"], "pending", "{}", result["diagnostics"]);
        let request = json!({"request":{"params":{"code":result["emission"]["code"]}}});
        result["first"] = request.clone();
        result["second"] = request;
        result
    };
    let valid = "theorem rev
let x : ℕ
let y : ℕ
assume h : x = y
show y = x
proof
by Lean Eq.symm h
end";
    let shadow = emit(&valid.replace("let x", "let Eq : ℕ\nlet x"));
    assert!(crate::conversion::arrange_for_test(&shadow)
        .unwrap_err()
        .message
        .contains("shadow"));
    for source in [
        valid,
        "define lift(n : ℕ) : ℝ = (↑n : ℝ)",
        "define points : Set ℝ = {x | x < 1}",
    ] {
        let mut generated = emit(source);
        let prepared = crate::conversion::arrange_for_test(&generated).unwrap();
        let code = prepared["code"].as_str().unwrap();
        assert!(crate::lean_import::inspect(code).is_ok(), "{code}");
        assert_eq!(prepared["origins"].as_array().unwrap().len(), 1);
        generated["second"]["request"]["params"]["code"] = json!("stale");
        assert!(crate::conversion::arrange_for_test(&generated).is_err());
    }
}

#[test]
fn explicit_export_keeps_written_applications() {
    // The control spaces every token so its byte map is independent of
    // the importer. The inspector supplies the admitted proof boundaries.
    let source = "import Mathlib.Data.Real.Basic

theorem exchange ( a b : ℕ ) ( h k : a = b ) : b = a := Eq.symm k
theorem applyProof ( P : Prop ) ( yes : P ) ( no : ¬ P ) : False := no yes
theorem addSame ( x y : ℝ ) ( h : x = y ) : x + 1 = y + 1 := congr ( congrArg Add.add h ) rfl
";
    let declarations = crate::lean_import::inspect(source).unwrap();
    let mut offset = 0;
    let mut mapping = vec![];
    for word in source.split_ascii_whitespace() {
        let start = offset + source[offset..].find(word).unwrap();
        offset = start + word.len();
        mapping.push([[start, offset]; 2]);
    }
    let input = json!({"source":source,"mapping":mapping,"declarations":declarations});
    let text = crate::conversion::natural::explicit_fixture(&input).unwrap();
    let reasons = text
        .lines()
        .filter_map(|line| line.trim().strip_prefix("by "))
        .collect::<Vec<_>>();
    assert_eq!(
        reasons,
        [
            "Lean Eq.symm k",
            "Lean no yes",
            "Lean congr ( congrArg Add.add h ) ( rfl )"
        ]
    );
    let preview = crate::completion::inspect(&text, "Explicit", 0);
    assert_eq!(preview["state"], "pending", "{}", preview["diagnostics"]);
    assert_eq!(preview["verified"], false);
    assert_eq!(preview["derivations"], json!([]));
}
