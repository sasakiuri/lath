//! Structural correspondence of already checked protocol-v2 declarations.
//!
//! The wire graph is a storage format. Equality concerns the ordered Core
//! expressions it denotes, including implicit arguments and universe levels.
//! The caller verifies the complete audit and retains the separate proof terms.

use crate::evidence;
use serde_json::{json, Value};
use std::collections::HashMap;

type Comparison = Result<(), Value>;

fn mismatch(path: &str, expected: &Value, actual: &Value) -> Value {
    json!({"code":"correspondence.mismatch", "path":path, "expected":expected, "actual":actual})
}

fn validate(row: &Value, side: &str, auxiliary: bool) -> Comparison {
    // Even a theorem body that is not compared must be a complete closed
    // graph. This also checks postorder, reachability, instance annotations
    // and de Bruijn scope before any graph indices are used.
    evidence::validate_declaration(row).map_err(|reason| {
        json!({"code":"correspondence.incomplete", "path":side,
               "expected":"complete Lean declaration", "actual":reason})
    })?;
    if auxiliary {
        let owner = row["owner"].as_str().unwrap_or_default();
        let suffix = row["name"]
            .as_str()
            .and_then(|name| name.strip_prefix(owner))
            .and_then(|name| name.strip_prefix("._proof_"));
        if owner.trim().is_empty()
            || owner.contains('\0')
            || !suffix.is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
        {
            return Err(mismatch(
                "owner",
                &json!("owner of lifted proof"),
                &row["owner"],
            ));
        }
    } else if row.get("owner").is_some() {
        return Err(mismatch("owner", &Value::Null, &row["owner"]));
    }
    Ok(())
}

fn identity(a: &Value, b: &Value, left: &str, right: &str) -> Comparison {
    for (row, kind) in [(a, left), (b, right)] {
        if row["kind"] != kind {
            return Err(mismatch("kind", &json!(kind), &row["kind"]));
        }
    }
    for key in ["name", "owner", "levelParams", "imports"] {
        if a[key] != b[key] {
            return Err(mismatch(key, &a[key], &b[key]));
        }
    }
    Ok(())
}

fn children(node: &Value) -> &'static [&'static str] {
    match node["kind"].as_str() {
        Some("app") => &["function", "argument"],
        Some("lambda" | "forall") => &["domain", "body"],
        Some("let") => &["type", "value", "body"],
        Some("proj") => &["structure"],
        _ => &[],
    }
}

fn attributes(node: &Value) -> impl Iterator<Item = (&str, &Value)> {
    let binder = matches!(node["kind"].as_str(), Some("lambda" | "forall" | "let"));
    node.as_object()
        .into_iter()
        .flatten()
        .filter_map(move |(key, value)| {
            let key = key.as_str();
            // Binder display names have no semantic role. Projection and
            // constant names, de Bruijn indices and all binder flags do.
            if (binder && key == "name") || children(node).contains(&key) {
                None
            } else {
                Some((key, value))
            }
        })
}

#[derive(Hash, Eq, PartialEq)]
struct Shape<'a> {
    attributes: Vec<(&'a str, &'a Value)>,
    operands: [usize; 3],
}

fn child(node: &Value, key: &str) -> usize {
    // validate_declaration has checked that each edge indexes an earlier node.
    node[key].as_u64().expect("validated Core edge") as usize
}

fn classes<'a>(nodes: &'a [Value], table: &mut HashMap<Shape<'a>, usize>) -> Vec<usize> {
    // Intern both DAGs in a single table. A hash match alone never establishes
    // equality. Full keys keep the ordered classes of the children. Even a
    // tower of applications sharing both children takes one pass per graph.
    let mut result = Vec::with_capacity(nodes.len());
    for node in nodes {
        let mut operands = [0; 3];
        for (i, field) in children(node).iter().enumerate() {
            operands[i] = result[child(node, field)];
        }
        let shape = Shape {
            attributes: attributes(node).collect(),
            operands,
        };
        let next = table.len();
        result.push(*table.entry(shape).or_insert(next));
    }
    result
}

fn expression(left: &Value, right: &Value, field: &str) -> Comparison {
    let a = left["nodes"].as_array().expect("validated Core graph");
    let b = right["nodes"].as_array().expect("validated Core graph");
    let mut table = HashMap::new();
    let left_classes = classes(a, &mut table);
    let right_classes = classes(b, &mut table);
    let (mut i, mut j) = (a.len() - 1, b.len() - 1);
    let mut path = field.to_owned();
    if left_classes[i] == right_classes[j] {
        return Ok(());
    }
    // Follow only the first different child. Diagnostics use field paths
    // from the root of the candidate rather than incidental graph numbers.
    loop {
        let (x, y) = (&a[i], &b[j]);
        if x["kind"] != y["kind"] {
            return Err(mismatch(&format!("{path}.kind"), &x["kind"], &y["kind"]));
        }
        for (key, value) in attributes(x) {
            if value != &y[key] {
                return Err(mismatch(&format!("{path}.{key}"), value, &y[key]));
            }
        }
        let Some(field) = children(x)
            .iter()
            .find(|key| left_classes[child(x, key)] != right_classes[child(y, key)])
        else {
            return Err(mismatch(&path, x, y));
        };
        path.push('.');
        path.push_str(field);
        i = child(x, field);
        j = child(y, field);
    }
}

/// A claim is specified as a definition with type Prop. A checked theorem
/// stores that proposition in its type, and its proof in a different graph.
pub(crate) fn compare(expected: &Value, actual: &Value, kind: &str, endpoint: bool) -> Comparison {
    if !matches!(kind, "def" | "theorem") {
        return Err(mismatch("kind", &json!(["def", "theorem"]), &json!(kind)));
    }
    validate(expected, "expected", false)?;
    validate(actual, "actual", false)?;
    identity(expected, actual, "def", if endpoint { kind } else { "def" })?;
    if kind == "theorem" {
        let typ = &expected["typeExpr"];
        let root = &typ["nodes"][child(typ, "root")];
        let prop = json!({"kind":"sort","level":"zero"});
        if root != &prop {
            return Err(mismatch("expected.typeExpr", &prop, root));
        }
        if endpoint {
            return expression(&expected["bodyExpr"], &actual["typeExpr"], "typeExpr");
        }
    }
    for key in ["typeExpr", "bodyExpr"] {
        expression(&expected[key], &actual[key], key)?;
    }
    Ok(())
}

/// A conversion preserves the full proof of each declaration. Checking a
/// proposition proxy via compare() would discard the proof position.
pub(crate) fn replay(expected: &Value, actual: &Value, auxiliary: bool) -> Comparison {
    validate(expected, "expected", auxiliary)?;
    validate(actual, "actual", auxiliary)?;
    let kind = expected["kind"].as_str().expect("validated declaration");
    identity(expected, actual, kind, kind)?;
    for field in ["typeExpr", "bodyExpr"] {
        expression(&expected[field], &actual[field], field)?;
    }
    for key in ["dependencies", "axioms"] {
        if expected[key] != actual[key] {
            return Err(mismatch(key, &expected[key], &actual[key]));
        }
    }
    Ok(())
}

/// Compare corresponding lifted proof signatures. The outer audit separately
/// checks ownership, dependencies, axiom policy and the complete inventory.
pub(crate) fn compare_auxiliary(expected: &Value, actual: &Value) -> Comparison {
    validate(expected, "expected", true)?;
    validate(actual, "actual", true)?;
    identity(expected, actual, "theorem", "theorem")?;
    expression(&expected["typeExpr"], &actual["typeExpr"], "typeExpr")
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    const EXPLICIT: &str = "Lean.BinderInfo.default";
    const INSTANCE: &str = "Lean.BinderInfo.instImplicit";
    const IMPLICIT: &str = "Lean.BinderInfo.implicit";

    fn constant(name: &str) -> Value {
        json!({"kind":"const", "name":name, "levels":[]})
    }

    fn prop() -> Value {
        json!({"kind":"sort","level":"zero"})
    }

    fn app(function: usize, argument: usize, binder: &str) -> Value {
        json!({"kind":"app","function":function,"argument":argument,"binderInfo":binder})
    }

    fn binder(kind: &str, name: &str, domain: usize, body: usize) -> Value {
        json!({"kind":kind,"name":name,"domain":domain,"body":body,"binderInfo":EXPLICIT})
    }

    // Structural fixtures only. No application in these tests receives proof
    // credit. Build fresh inventories so a changed constant can reach the
    // correspondence check instead of failing a stale dependency audit.
    fn record(kind: &str, typ: Vec<Value>, body: Vec<Value>) -> Value {
        let mut row = json!({
            "name":"sample","kind":kind,"type":"display","levelParams":[],
            "imports":["Mathlib.Data.Real.Basic"],"axioms":[],"instances":{}
        });
        let mut dependencies = BTreeSet::new();
        for (key, nodes) in [("typeExpr", typ), ("bodyExpr", body)] {
            let mut instances = vec![];
            for (i, node) in nodes.iter().enumerate() {
                if node["kind"] == "const" {
                    dependencies.insert(node["name"].as_str().unwrap().to_owned());
                }
                if node["kind"] == "app" && node["binderInfo"] == INSTANCE {
                    instances.push(i);
                }
            }
            row["instances"][key] = json!(instances);
            row[key] = json!({"root":nodes.len()-1,"nodes":nodes});
        }
        row["dependencies"] = json!(dependencies);
        row
    }

    fn proxy(body: Vec<Value>) -> Value {
        record("def", vec![prop()], body)
    }

    fn changed(result: Comparison, path: &str) -> Value {
        let issue = result.unwrap_err();
        assert_eq!(issue["code"], "correspondence.mismatch");
        assert_eq!(issue["path"], path);
        assert_ne!(issue["expected"], issue["actual"]);
        issue
    }

    #[test]
    fn claim_and_proof_positions() {
        let claim = proxy(vec![constant("True")]);
        let proof = record(
            "theorem",
            vec![constant("True")],
            vec![constant("True.intro")],
        );
        compare(&claim, &claim, "theorem", false).unwrap();
        compare(&claim, &proof, "theorem", true).unwrap();
        changed(compare(&claim, &proof, "theorem", false), "kind");
        changed(compare(&claim, &claim, "theorem", true), "kind");
        changed(compare(&proof, &proof, "theorem", true), "kind");
        changed(compare(&claim, &claim, "axiom", true), "kind");

        // Keeping the old proposition in the proof slot cannot rescue a
        // different endpoint type, even if the pretty-printed type is equal.
        let wrong = record("theorem", vec![constant("False")], vec![constant("True")]);
        let issue = changed(compare(&claim, &wrong, "theorem", true), "typeExpr.name");
        assert_eq!(issue["expected"], "True");
        assert_eq!(issue["actual"], "False");
        let changed_claim = proxy(vec![constant("False")]);
        changed(
            compare(&claim, &changed_claim, "theorem", false),
            "bodyExpr.name",
        );
        let not_prop = record("def", vec![constant("Nat")], vec![constant("True")]);
        changed(
            compare(&not_prop, &proof, "theorem", true),
            "expected.typeExpr",
        );
        changed(compare(&claim, &not_prop, "def", true), "typeExpr.kind");
    }

    #[test]
    fn scoped_binders_and_order() {
        let body = vec![
            constant("Nat"),
            constant("Real"),
            json!({"kind":"bvar","index":1}),
            binder("forall", "y", 1, 2),
            binder("forall", "x", 0, 3),
        ];
        let original = proxy(body.clone());
        let mut renamed = body.clone();
        renamed[3]["name"] = json!("other");
        renamed[4]["name"] = json!("another");
        compare(&original, &proxy(renamed.clone()), "theorem", false).unwrap();
        renamed[2]["index"] = json!(0);
        changed(
            compare(&original, &proxy(renamed), "theorem", false),
            "bodyExpr.body.body.index",
        );
        let mut reversed = body.clone();
        reversed.swap(0, 1);
        changed(
            compare(&original, &proxy(reversed), "theorem", false),
            "bodyExpr.domain.name",
        );
        let mut implicit = body;
        implicit[3]["binderInfo"] = json!(IMPLICIT);
        changed(
            compare(&original, &proxy(implicit), "theorem", false),
            "bodyExpr.body.binderInfo",
        );

        let local = proxy(vec![
            constant("Nat"),
            json!({"kind":"nat","value":"3"}),
            json!({"kind":"bvar","index":0}),
            json!({"kind":"let","type":0,"value":1,"body":2,"name":"n","nonDependent":false}),
            binder("lambda", "p", 0, 3),
        ]);
        let mut edited = local.clone();
        edited["bodyExpr"]["nodes"][3]["name"] = json!("m");
        edited["bodyExpr"]["nodes"][4]["name"] = json!("q");
        compare(&local, &edited, "def", true).unwrap();
        edited["bodyExpr"]["nodes"][3]["nonDependent"] = json!(true);
        changed(
            compare(&local, &edited, "def", true),
            "bodyExpr.body.nonDependent",
        );
    }

    #[test]
    fn graph_sharing_and_numbering() {
        let shared = proxy(vec![
            constant("f"),
            constant("x"),
            app(0, 1, IMPLICIT),
            app(2, 1, INSTANCE),
        ]);
        let copied = proxy(vec![
            constant("x"),
            constant("f"),
            app(1, 0, IMPLICIT),
            constant("x"),
            app(2, 3, INSTANCE),
        ]);
        assert_ne!(shared["instances"], copied["instances"]);
        compare(&shared, &copied, "def", true).unwrap();
        compare(&copied, &shared, "def", false).unwrap();

        // Expanding either side to a tree or recursing down the spine would
        // make this valid postorder graph unsuitable for comparison.
        let mut nodes = vec![constant("p")];
        for i in 0..4096 {
            nodes.push(app(i, i, EXPLICIT));
        }
        let tower = proxy(nodes);
        compare(&tower, &tower, "def", true).unwrap();
        let mut different = tower.clone();
        different["bodyExpr"]["nodes"][0]["levels"] = json!(["zero"]);
        let issue = compare(&tower, &different, "def", true).unwrap_err();
        assert_eq!(
            issue["path"],
            format!("bodyExpr{}.levels", ".function".repeat(4096))
        );
    }

    #[test]
    fn constants_instances_and_casts() {
        let cast = |head, instance, info| {
            proxy(vec![
                constant(head),
                constant(instance),
                app(0, 1, info),
                json!({"kind":"nat","value":"2"}),
                app(2, 3, EXPLICIT),
            ])
        };
        let expected = cast("Nat.cast", "Real.instNatCast", INSTANCE);
        for (row, field) in [
            (
                cast("Int.cast", "Real.instNatCast", INSTANCE),
                "function.name",
            ),
            (cast("Nat.cast", "otherCast", INSTANCE), "argument.name"),
            (cast("Nat.cast", "Real.instNatCast", IMPLICIT), "binderInfo"),
        ] {
            changed(
                compare(&expected, &row, "def", true),
                &format!("bodyExpr.function.{field}"),
            );
        }
        let mut literal = expected.clone();
        literal["bodyExpr"]["nodes"][3]["value"] = json!("3");
        changed(
            compare(&expected, &literal, "def", false),
            "bodyExpr.argument.value",
        );

        let project = |name: &str, index: usize| {
            proxy(vec![
                constant("pair"),
                json!({"kind":"proj","name":name,"index":index,"structure":0}),
            ])
        };
        let first = project("Prod", 0);
        changed(
            compare(&first, &project("Prod", 1), "def", true),
            "bodyExpr.index",
        );
        changed(
            compare(&first, &project("Other", 0), "def", true),
            "bodyExpr.name",
        );
    }

    #[test]
    fn universes_and_metadata() {
        let mut first = proxy(vec![constant("Eq")]);
        first["levelParams"] = json!(["u", "v"]);
        first["bodyExpr"]["nodes"][0]["levels"] = json!([{"max":[{"param":"u"},{"param":"v"}]}]);
        let mut second = first.clone();
        second["type"] = json!("another pretty printing");
        compare(&first, &second, "def", true).unwrap();
        for levels in [
            json!([{"max":[{"param":"v"},{"param":"u"}]}]),
            json!([{"imax":[{"param":"u"},{"param":"v"}]}]),
            json!([{"succ":{"param":"u"}}]),
        ] {
            let mut other = first.clone();
            other["bodyExpr"]["nodes"][0]["levels"] = levels;
            changed(compare(&first, &other, "def", true), "bodyExpr.levels");
        }
        second["levelParams"] = json!(["v", "u"]);
        changed(compare(&first, &second, "def", true), "levelParams");
        second = first.clone();
        second["name"] = json!("other");
        changed(compare(&first, &second, "def", false), "name");
        second = first.clone();
        second["typeExpr"]["nodes"][0]["level"] = json!({"succ":"zero"});
        changed(compare(&first, &second, "def", false), "typeExpr.level");
    }

    #[test]
    fn missing_and_partial_evidence() {
        let row = proxy(vec![constant("True")]);
        for key in row.as_object().unwrap().keys() {
            let mut broken = row.clone();
            broken.as_object_mut().unwrap().remove(key);
            for (a, b) in [(&broken, &row), (&row, &broken), (&broken, &broken)] {
                let issue = compare(a, b, "def", true).unwrap_err();
                assert_eq!(issue["code"], "correspondence.incomplete");
            }
        }
        let proof = record(
            "theorem",
            vec![constant("True")],
            vec![constant("True.intro")],
        );
        for bad in [
            Value::Null,
            json!({"root":0,"nodes":[]}),
            json!({"root":0,"nodes":[{"kind":"bvar","index":0}]}),
            json!({"root":0,"nodes":[app(0,0,EXPLICIT)]}),
            json!({"root":1,"nodes":[constant("True.intro"),app(0,0,INSTANCE)]}),
        ] {
            let mut broken = proof.clone();
            broken["bodyExpr"] = bad;
            assert!(compare(&row, &broken, "theorem", true).is_err());
        }
        let mut unsupported = row;
        unsupported["imports"] = json!(["Other"]);
        assert!(compare(&unsupported, &unsupported, "def", true).is_err());
    }

    #[test]
    fn auxiliary_identity_and_type() {
        let mut first = record(
            "theorem",
            vec![constant("True")],
            vec![constant("True.intro")],
        );
        first["name"] = json!("sample._proof_1");
        first["owner"] = json!("sample");
        compare_auxiliary(&first, &first).unwrap();
        let mut second = first.clone();
        second["name"] = json!("sample._proof_2");
        changed(compare_auxiliary(&first, &second), "name");
        second = first.clone();
        second["owner"] = json!("other");
        changed(compare_auxiliary(&first, &second), "owner");
        second = first.clone();
        second["typeExpr"]["nodes"][0]["levels"] = json!(["zero"]);
        changed(compare_auxiliary(&first, &second), "typeExpr.levels");
        second["owner"] = Value::Null;
        assert!(compare_auxiliary(&second, &second).is_err());
    }
}
