//! Local diagnostics and dependency state. A pending item still requires proof
//! replay, independent typed correspondence and a kernel audit.

use serde_json::{json, Value};
use std::collections::{BTreeSet, HashMap, HashSet};

fn anchor(origin: &str) -> &str {
    origin.split('/').nth(1).unwrap_or("")
}

fn problem(row: &Value, code: &str) -> Value {
    let mut issue = json!({"origin":row["origin"],"code":code});
    if let Some(code) = row["fraction"]["error"].as_str() {
        issue["code"] = json!(code);
        issue["message"] = json!(super::rational::message(code));
        issue["actual"] = row["fraction"]["written"].clone();
    } else if row["kind"] == "expression" {
        for field in ["op", "expected", "value", "candidates"] {
            if let Some(value) = row.get(field) {
                issue[field] = value.clone();
            }
        }
        if code == "type.ambiguous" {
            issue["hint"] = json!("Annotate a scalar operand with its intended domain.");
        }
    }
    issue
}

// These names can head inert legacy applications. They do not introduce
// assumptions, validate an argument, or authorize execution. Never match a
// later argument or a logical premise by spelling in this table.
const LEGACY_HEADS: &[&str] = &[
    "Eq.refl",
    "Eq.symm",
    "Eq.trans",
    "Iff.intro",
    "Nat.cast_inj.mp",
    "Nat.cast_inj.mpr",
    "Nat.cast_le.mp",
    "Nat.cast_le.mpr",
    "Nat.cast_lt.mp",
    "Nat.cast_lt.mpr",
    "Nat.succ_le_succ",
    "Nat.zero_le",
    "Or.inl",
    "Or.inr",
    "Set.Subset.refl",
    "Set.Subset.trans",
    "abs_le_of_sq_le_sq",
    "add_assoc",
    "add_comm",
    "add_le_add",
    "add_left_comm",
    "add_lt_add",
    "add_lt_add_of_le_of_lt",
    "add_lt_add_of_lt_of_le",
    "add_mul",
    "add_nonneg",
    "add_pos",
    "add_right_comm",
    "add_zero",
    "congr",
    "congrArg",
    "congrFun",
    "le_abs_self",
    "le_add_of_nonneg_left",
    "le_add_of_nonneg_right",
    "le_antisymm",
    "le_of_eq",
    "le_of_lt",
    "le_refl",
    "le_trans",
    "lt_add_of_pos_left",
    "lt_add_of_pos_right",
    "lt_add_one",
    "lt_of_le_of_lt",
    "lt_of_lt_of_le",
    "lt_trans",
    "mul_add",
    "mul_assoc",
    "mul_comm",
    "mul_le_mul",
    "mul_le_mul_of_nonneg_left",
    "mul_le_mul_of_nonneg_right",
    "mul_le_mul_of_nonpos_left",
    "mul_le_mul_of_nonpos_right",
    "mul_left_comm",
    "mul_lt_mul",
    "mul_lt_mul_of_neg_left",
    "mul_lt_mul_of_neg_right",
    "mul_lt_mul_of_pos_left",
    "mul_lt_mul_of_pos_of_nonneg",
    "mul_lt_mul_of_pos_right",
    "mul_nonneg",
    "mul_one",
    "mul_pos",
    "mul_right_comm",
    "mul_self_nonneg",
    "mul_two",
    "mul_zero",
    "one_mul",
    "pow_two",
    "rfl",
    "sq_nonneg",
    "two_mul",
    "zero_add",
    "zero_le_one",
    "zero_lt_one",
    "zero_mul",
];

pub(crate) fn is_library(name: &str) -> bool {
    LEGACY_HEADS.binary_search(&name).is_ok() || matches!(name, "Add.add" | "Mul.mul")
}

// A reference in an argument position is never promoted to a theorem.
// Identify heads by syntax identity, including inside nested applications.
fn library_uses(mir: &Value, nodes: &HashMap<&str, &Value>) -> Vec<Value> {
    let syntax: HashMap<_, _> = mir["syntax"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| (s["id"].as_str().unwrap(), s))
        .collect();
    let uses: HashMap<_, _> = nodes
        .values()
        .filter(|n| n["kind"] == "use")
        .map(|u| (u["origin"].as_str().unwrap(), *u))
        .collect();
    let mut allowed = HashSet::new();
    for app in syntax.values().filter(|s| s["kind"] == "application") {
        let children = app["children"].as_array().unwrap();
        let Some(&head) = children
            .first()
            .and_then(Value::as_str)
            .and_then(|id| uses.get(id))
        else {
            continue;
        };
        let name = head["name"].as_str().unwrap();
        if head["status"] != "unknown" || LEGACY_HEADS.binary_search(&name).is_err() {
            continue;
        }
        allowed.insert(head["id"].as_str().unwrap());
        // The explicitly selected congruence lemma can take the specified
        // binary operation as its first argument, without making that
        // operation a general-purpose theorem or proof argument.
        if matches!(name, "congrArg" | "congrFun") {
            let Some(arg) = children
                .get(1)
                .and_then(Value::as_str)
                .and_then(|id| syntax.get(id))
            else {
                continue;
            };
            if let Some([child]) = arg["children"].as_array().map(Vec::as_slice) {
                if let Some(op) = child.as_str().and_then(|id| uses.get(id)) {
                    if op["status"] == "unknown"
                        && matches!(op["name"].as_str(), Some("Add.add" | "Mul.mul"))
                    {
                        allowed.insert(op["id"].as_str().unwrap());
                    }
                }
            }
        }
    }
    let mut library = Vec::new();
    for edge in mir["edges"].as_array().unwrap() {
        if edge["role"] != "uses" {
            continue;
        }
        let owner = edge["from"].as_str().unwrap();
        let reason = nodes[owner];
        let target = nodes[edge["to"].as_str().unwrap()];
        if reason["kind"] == "reason"
            && matches!(reason["form"].as_str(), Some("application" | "explicit"))
            && allowed.contains(target["id"].as_str().unwrap())
            && is_library(target["name"].as_str().unwrap())
        {
            library.push(json!({"id":target["id"],"name":target["name"],"reason":owner}));
        }
    }
    library
}

fn local(row: &Value, approved: &HashSet<&str>) -> Option<&'static str> {
    match (row["kind"].as_str()?, row["status"].as_str().unwrap_or("")) {
        ("declaration", "invalid") => Some("scope.duplicate"),
        ("declaration", _) if row["form"] == "axiom" && !approved.contains(row["id"].as_str()?) => {
            Some("axiom.unapproved")
        }
        ("binder" | "step", "invalid") => Some("scope.capture"),
        ("binder", "unknown") => Some("scope.unknown_binder"),
        ("expression", "invalid") => Some("type.mismatch"),
        ("expression", "ambiguous") => Some("type.ambiguous"),
        ("expression" | "use", "unknown") => Some("scope.unbound"),
        ("step", "unknown") => Some("proof.quantifier"),
        ("paper" | "module", "unknown") => Some("document.unresolved"),
        ("paper" | "module", "ambiguous") => Some("document.duplicate"),
        _ => None,
    }
}

pub(super) fn state(code: &str) -> &'static str {
    match code {
        "proof.hole"
        | "proof.incomplete_dependency"
        | "proof.unsupported"
        | super::rational::MISSING
        | "scope.limit" => "incomplete",
        _ => "rejected",
    }
}

pub(super) fn check(
    mir: &Value,
    issues: &mut Vec<Value>,
    approved: &HashSet<&str>,
) -> (Vec<Value>, Vec<Value>) {
    let nodes = mir["nodes"].as_array().unwrap();
    let mut own = HashMap::new();
    let mut names = HashSet::new();
    let mut dependencies: HashMap<&str, Vec<(&Value, &str)>> = HashMap::new();
    let by_id: HashMap<_, _> = nodes
        .iter()
        .map(|n| (n["id"].as_str().unwrap(), n))
        .collect();
    let library = library_uses(mir, &by_id);
    let heads: HashSet<_> = library
        .iter()
        .map(|row| row["id"].as_str().unwrap())
        .collect();
    for node in nodes {
        if heads.contains(node["id"].as_str().unwrap()) {
            continue;
        }
        if let Some(code) = local(node, approved) {
            let mut issue = problem(node, code);
            if issue["code"] == "type.mismatch" {
                let args: Option<Vec<_>> = node["args"].as_array().and_then(|args| {
                    args.iter()
                        .map(|key| by_id.get(key.as_str()?)?["type"].as_str())
                        .collect()
                });
                if let Some(types) = args.filter(|ts| !ts.is_empty()) {
                    let op = node["op"].as_str().unwrap_or_default();
                    let domains = types.join(", ");
                    issue["actual"] = json!(types);
                    issue["message"] = json!(format!(
                        "Cannot apply {op} to operands of type {domains} in this context."
                    ));
                }
            }
            issues.push(issue);
        }
        let label = if node["kind"] == "declaration" {
            node["name"].as_str()
        } else if node["form"] == "equation" {
            node["value"].as_str()
        } else {
            None
        };
        if let Some(label) = label {
            if !names.insert(label) && node["status"] != "invalid" {
                issues.push(problem(node, "document.duplicate"));
            }
        }
    }
    for edge in mir["edges"].as_array().unwrap() {
        let role = edge["role"].as_str().unwrap();
        if !matches!(role, "refers" | "target") {
            continue;
        }
        let source = by_id[edge["from"].as_str().unwrap()];
        let target = edge["to"].as_str().unwrap();
        if role == "refers" && mir["external"].get(target).is_some() {
            // The project graph owns this cross-unit dependency.
            continue;
        }
        if role == "refers" && by_id[target]["kind"] == "declaration" {
            let owner = anchor(source["origin"].as_str().unwrap());
            dependencies
                .entry(owner)
                .or_default()
                .push((source, target));
        }
        if role == "target"
            && source["form"] == "export"
            && (by_id[target]["kind"] != "declaration" || by_id[target]["visibility"] != "public")
        {
            issues.push(problem(source, "module.private_export"));
        }
    }
    for issue in issues.iter() {
        let Some(origin) = issue["origin"].as_str() else {
            continue;
        };
        let status = state(issue["code"].as_str().unwrap());
        let current = own.entry(anchor(origin).to_owned()).or_insert(status);
        if status == "rejected" {
            *current = status;
        }
    }
    let mut results = Vec::new();
    let mut previous = HashMap::new();
    let mut closure: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    for decl in nodes.iter().filter(|row| row["kind"] == "declaration") {
        let key = decl["id"].as_str().unwrap();
        let scope = anchor(decl["origin"].as_str().unwrap());
        let default = if decl["form"] == "conjecture" {
            "conjecture"
        } else {
            "pending"
        };
        let mut status = *own.get(scope).unwrap_or(&default);
        let mut used = BTreeSet::new();
        for &(source, target) in dependencies.get(scope).into_iter().flatten() {
            let definition = by_id[target];
            used.insert(definition["name"].as_str().unwrap());
            if let Some(earlier) = closure.get(target) {
                used.extend(earlier);
            }
            let code = match previous.get(target).copied() {
                Some("pending") => continue,
                Some("incomplete") => "proof.incomplete_dependency",
                Some("conjecture") => "proof.conjecture",
                _ => "proof.rejected_dependency",
            };
            let mut issue = problem(source, code);
            issue["dependency"] = definition["name"].clone();
            issues.push(issue);
            if status != "rejected" {
                status = state(code);
            }
        }
        results.push(json!({"id":key,"name":decl["name"],"state":status,"dependencies":used}));
        previous.insert(key, status);
        closure.insert(key, used);
    }

    // Lookup by syntax identity, never by printed name or substring position.
    let spans: HashMap<_, _> = mir["syntax"]
        .as_array()
        .unwrap()
        .iter()
        .map(|n| (n["id"].as_str().unwrap(), &n["span"]))
        .collect();
    for issue in issues.iter_mut() {
        let origin = issue["origin"].as_str().unwrap_or("syntax");
        issue["span"] = (*spans.get(origin).unwrap_or(&spans["syntax"])).clone();
    }
    issues.sort_by_key(|issue| issue["span"][0].as_u64());
    (results, library)
}
