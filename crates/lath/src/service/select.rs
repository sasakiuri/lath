//! Select only obligations emitted by the shared scope checker. Branch and
//! chain containers do not consume a public step number. The two obligations
//! of a "since" step share one number and remain separately inspectable.
use super::Fault;
use crate::{search, settings::sha256};
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub(super) fn items(value: &Value) -> &[Value] {
    value.as_array().map(Vec::as_slice).unwrap_or_default()
}

pub(super) fn span(value: &Value) -> Option<[usize; 2]> {
    Some([
        value[0].as_u64()?.try_into().ok()?,
        value[1].as_u64()?.try_into().ok()?,
    ])
}

pub(super) fn node<'a>(report: &'a Value, id: &Value) -> Option<&'a Value> {
    items(&report.get("resolution").unwrap_or(report)["mir"]["nodes"])
        .iter()
        .find(|n| n["id"] == *id)
}

pub(super) struct Step<'a> {
    pub entry: &'a Value,
    pub ordinal: usize,
    pub line: usize,
}

fn unavailable() -> Fault {
    Fault::unavailable(
        "step.context",
        "The selected step lacks a complete source context",
    )
}

pub(super) fn locate<'a>(
    source: &str,
    report: &'a Value,
    declaration: &str,
    selector: &str,
) -> Result<Step<'a>, Fault> {
    if report["revision"] != sha256(source.as_bytes()) {
        return Err(unavailable());
    }
    let declarations = items(&report["resolution"]["declarations"])
        .iter()
        .filter(|d| d["name"] == declaration)
        .count();
    if declarations > 1 {
        return Err(Fault::new("step.ambiguous", "Duplicate declaration name"));
    }
    let mut found = None;
    let mut ordinal = 0;
    let mut last = &Value::Null;
    let mut previous = 0;
    let mut line = 1;
    for entry in items(&report["completion"]["entries"])
        .iter()
        .filter(|e| e["declaration"] == declaration)
    {
        if entry["step"] != *last {
            ordinal += 1;
            last = &entry["step"];
        }
        let [start, end] = span(&entry["source"]).ok_or_else(unavailable)?;
        let text = source.get(start..end).ok_or_else(unavailable)?;
        line += source
            .get(previous..start)
            .ok_or_else(unavailable)?
            .matches('\n')
            .count();
        previous = start;
        let lines = text.trim_end().matches('\n').count();
        if selector == format!("s{ordinal}")
            || (selector.starts_with('?') && entry["name"] == selector)
            || (line..=line + lines).any(|n| selector == format!("line:{n}"))
        {
            if found
                .as_ref()
                .is_some_and(|s: &Step<'_>| s.ordinal != ordinal)
            {
                return Err(Fault::new(
                    "step.ambiguous",
                    "Selector matches multiple proof steps",
                ));
            }
            found = Some(Step {
                entry,
                ordinal,
                line,
            });
        }
    }
    found.ok_or_else(|| {
        Fault::new(
            "step.missing",
            "Expected a unique proof step in this declaration",
        )
    })
}

pub(super) type Names<'a> = BTreeMap<&'a str, &'a str>;

pub(super) fn names(report: &Value) -> Names<'_> {
    items(&report.get("resolution").unwrap_or(report)["mir"]["nodes"])
        .iter()
        .filter_map(|row| Some((row["id"].as_str()?, row["name"].as_str()?)))
        .collect()
}

// Display only typed obligations, never Lean commands. Draft projections
// using this notation must pass parsing and an independent scope comparison.
pub(super) fn render(term: &Value, names: &Names<'_>, typed: bool) -> Option<String> {
    fn display(v: &Value, names: &Names<'_>, typed: bool, nested: bool) -> Option<String> {
        let op = v[0].as_str()?;
        let arg = |i: usize| {
            let comparison = matches!(op, "=" | "≠" | "<" | "≤" | ">" | "≥" | "∈" | "⊆")
                && matches!(v[i][0].as_str(), Some("+" | "*" | "^ 2"));
            let left_associative = i == 2 && matches!(op, "+" | "*") && v[i][0] == op;
            let application =
                matches!(op, "=" | "≠" | "<" | "≤" | ">" | "≥" | "∈" | "⊆") && v[i][0] == "apply";
            let group = typed || !(comparison || left_associative || application);
            display(&v[i], names, typed, group)
        };
        let name = |t: &Value| Some(*names.get(t.as_str()?)?);
        let text = match op {
            "reference" => return Some(name(&v[2])?.to_owned()),
            "number" if typed => return Some(format!("({} : {})", v[2].as_str()?, v[1].as_str()?)),
            "number" => return Some(v[2].as_str()?.to_owned()),
            "⊥" => return Some(op.to_owned()),
            "∀" | "∃" => format!(
                "{op} {} : {}, {}",
                name(&v[2])?,
                v[3].as_str()?,
                display(&v[4], names, typed, false)?
            ),
            "apply" => format!("{} {}", arg(2)?, arg(3)?),
            "↑" | "↑ℤ" | "↑ℚ" => {
                return Some(format!("(↑{} : {})", arg(2)?, v[1].as_str()?))
            }
            "neg" => format!("-{}", arg(2)?),
            "¬" => format!("¬{}", arg(2)?),
            "^ 2" => format!("{} ^ 2", arg(2)?),
            "+" | "-" | "*" | "/" | "=" | "≠" | "<" | "≤" | ">" | "≥" | "∈" | "⊆" | "∩" | "∪"
            | "∘" | "∧" | "∨" | "→" | "↔" => {
                format!("{} {op} {}", arg(2)?, arg(3)?)
            }
            _ => return None,
        };
        Some(if nested { format!("({text})") } else { text })
    }
    display(term, names, typed, false)
}

pub(super) fn numbered_holes(report: &Value) -> impl Iterator<Item = (&str, usize, &Value)> {
    let mut counts = BTreeMap::new();
    let mut last = &Value::Null;
    items(&report["completion"]["entries"])
        .iter()
        .filter_map(move |e| {
            let d = e["declaration"].as_str()?;
            let count = counts.entry(d).or_insert(0usize);
            if *last != e["step"] {
                *count += 1;
                last = &e["step"];
            }
            let name = e["name"].as_str()?;
            (name.starts_with('?') || matches!(name, "sorry" | "admit")).then_some((d, *count, e))
        })
}

pub(super) fn holes(report: &Value) -> Vec<Value> {
    numbered_holes(report)
        .map(|(d, count, e)| {
            json!({"ref":format!("{d}.s{count}"),"declaration":d,"step":format!("s{count}"),
            "name":e["name"],"goal":e["goal"],"context":e["context"],"premises":e["premises"],
            "stepId":e["step"],"reason":e["reason"]})
        })
        .collect()
}

// Paths index the arrays of the original typed goal, before reduction.
// Keep repeated casts distinct, including those nested inside another cast.
fn casts(
    term: &Value,
    names: &Names<'_>,
    path: &mut Vec<usize>,
    out: &mut Vec<Value>,
) -> Option<()> {
    if matches!(term[0].as_str(), Some("↑" | "↑ℤ" | "↑ℚ")) {
        out.push(json!({"path":path,"from":term[2][1],"to":term[1],
            "operand":term[2],"written":render(&term[2],names,false)?}));
    }
    for (i, child) in term.as_array()?.iter().enumerate().skip(2) {
        if child.is_array() {
            path.push(i);
            casts(child, names, path, out)?;
            path.pop();
        }
    }
    Some(())
}

// Attach legacy display fields only after checking the typed inputs. The
// original IDs, term graphs and selected proof tree remain authoritative.
fn display_fields(candidate: &mut Value, goal: &Value, names: &Names<'_>) -> Option<()> {
    let prerequisites = items(&candidate["prerequisites"]);
    let premises = prerequisites
        .iter()
        .map(|term| render(term, names, false))
        .collect::<Option<Vec<_>>>()?;
    let evidence = items(&candidate["evidence"])
        .iter()
        .filter_map(Value::as_str)
        .filter_map(|id| names.get(id))
        .collect::<Vec<_>>();
    if matches!(
        candidate["name"].as_str(),
        Some("lt_of_le_of_lt" | "lt_of_lt_of_le" | "lt_trans" | "le_trans" | "Eq.trans")
    ) && candidate["kind"] != "local"
    {
        let [left, right] = prerequisites else {
            return None;
        };
        if left[2] != goal[2] || left[3] != right[2] || right[3] != goal[3] {
            return None;
        }
        candidate["substitutions"] = json!({"a":left[2],"b":left[3],"c":right[3]});
        candidate["origin"] = json!(if goal[0] == "=" {
            "Init.Prelude"
        } else {
            "Mathlib.Order.Defs.PartialOrder"
        });
        candidate["method"] = json!("transitivity");
        candidate["meaning"] = json!("Compose the comparisons through their shared endpoint.");
    }
    let mut bindings = json!({});
    for (k, term) in candidate["substitutions"].as_object().into_iter().flatten() {
        bindings[k] = json!(render(term, names, false)?);
    }
    candidate["bindings"] = bindings;
    candidate["premises"] = json!(premises);
    candidate["type"] = json!(render(goal, names, false)?);
    candidate["evidenceNames"] = json!(evidence);
    Some(())
}

// A failed sign condition explains a missing argument only when it is
// exactly the other summand's required comparison with zero.
fn blocked_sum(goal: &Value, blocked: &Value, names: &Names<'_>) -> Option<Value> {
    let x = &goal[2];
    let sum = &goal[3];
    let y = &blocked[3];
    if sum[0] != "+"
        || blocked[0] != goal[0]
        || blocked[2] != json!(["number", x[1], "0"])
        || !matches!(x[1].as_str(), Some("ℕ" | "ℝ"))
        || x[1] != y[1]
        || sum[1] != x[1]
    {
        return None;
    }
    let side = if sum[2] == *x && sum[3] == *y {
        "right"
    } else if sum[3] == *x && sum[2] == *y {
        "left"
    } else {
        return None;
    };
    let (name, reference, method, meaning) = match goal[0].as_str()? {
        "<" => {
            let name = format!("lt_add_of_pos_{side}");
            let operand = render(x, names, false)?;
            let arg = if matches!(x[0].as_str(), Some("reference" | "number")) {
                operand
            } else {
                format!("({operand})")
            };
            (
                name.clone(),
                format!("{name} {arg} ?p1"),
                "adding a positive quantity",
                format!("a positive {side} summand increases the sum"),
            )
        }
        "≤" => {
            let name = format!("le_add_of_nonneg_{side}");
            (
                name.clone(),
                format!("{name} ?p1"),
                "adding a nonnegative quantity",
                format!("adding a nonnegative {side} summand"),
            )
        }
        _ => return None,
    };
    Some(
        json!({"name":name,"reference":reference,"method":method,"meaning":meaning,"origin":"Mathlib",
        "substitutions":{"a":x,"b":y},"term":null,"prerequisites":[blocked],"evidence":[null],
        "remaining":[render(blocked,names,false)?],"missing":[blocked]}),
    )
}

// Only offer this partial application if the failed product proof
// reports exactly one factor's sign and the other is a scoped premise.
fn blocked_product(goal: &Value, entry: &Value, names: &Names<'_>) -> Option<Value> {
    let product = &goal[3];
    if goal[0] != "<"
        || product[0] != "*"
        || !matches!(product[1].as_str(), Some("ℝ" | "ℕ"))
        || goal[2] != json!(["number", product[1], "0"])
    {
        return None;
    }
    let sign = |i: usize| json!(["<", "Prop", goal[2], product[i]]);
    let signs = [sign(2), sign(3)];
    let missing = signs.iter().position(|s| s == &entry["blockedOn"])?;
    let other = 1 - missing;
    let present = items(&entry["context"]).iter().find(|id| {
        id.as_str()
            .is_some_and(|s| entry["premises"][s] == signs[other])
    })?;
    let mut evidence = [Value::Null, Value::Null];
    evidence[other] = present.clone();
    let mut args = ["?p1", "?p2"];
    args[other] = *names.get(present.as_str()?)?;
    let needed = &signs[missing];
    Some(
        json!({"name":"mul_pos","reference":format!("mul_pos {} {}",args[0],args[1]),
        "term":null,"prerequisites":signs,"evidence":evidence,
        "remaining":[render(needed,names,false)?],"missing":[needed]}),
    )
}

// The mixed strict/weak composition rules are not entries in the generic
// theorem index. Report the missing half of a two-edge path only from a
// concrete allowed edge and a typed endpoint, without inventing a midpoint.
fn partial_chain(indexed: &mut Value, names: &Names<'_>) -> Option<Value> {
    let count = indexed["premises"].as_object()?.len() as u64;
    let work = indexed["work"].as_u64()?;
    if count == 0
        || indexed["goal"][0] != "<"
        || work + 2 * count + 1 > indexed["budget"].as_u64()?
    {
        return None;
    }
    indexed["work"] = json!(work + 2 * count + 1);
    let facts = indexed["premises"].as_object()?;
    let goal = &indexed["goal"];
    let (x, z) = (&goal[2], &goal[3]);
    if !matches!(x[1].as_str(), Some("ℕ" | "ℝ")) || x[1] != z[1] {
        return None;
    }
    for (id, p) in facts {
        if p[2][1] != x[1] || p[3][1] != x[1] {
            continue;
        }
        let (name, missing, first) = match (p[0].as_str()?, p[2] == *x, p[3] == *z) {
            ("≤", true, _) => ("lt_of_le_of_lt", json!(["<", "Prop", p[3], z]), true),
            ("<", true, _) => ("lt_of_lt_of_le", json!(["≤", "Prop", p[3], z]), true),
            ("≤", _, true) => ("lt_of_lt_of_le", json!(["<", "Prop", x, p[2]]), false),
            ("<", _, true) => ("lt_of_le_of_lt", json!(["≤", "Prop", x, p[2]]), false),
            _ => continue,
        };
        if missing == *goal || facts.values().any(|fact| *fact == missing) {
            return None;
        }
        let mut candidate = json!({"kind":"template","name":name,"term":null,"missing":[missing],
            "prerequisites":if first {json!([p,missing])}else{json!([missing,p])},
            "evidence":if first {json!([id,null])}else{json!([null,id])}});
        describe(&mut candidate, names)?;
        return Some(candidate);
    }
    None
}

// Flatten only the outer equality chain. A change inside a summand
// stays attached to its congruence proof. Index the existing trace so
// clients can expand its inputs without copying the proof tree.
fn calculation(trace: &Value, names: &Names<'_>) -> Option<Vec<Value>> {
    let links = trace["links"].as_array()?;
    let root = usize::try_from(trace["root"].as_u64()?).ok()?;
    let mut pending = vec![(root, false)];
    let mut current = &trace["reduced"][2];
    let mut lines = Vec::new();
    while let Some((i, reverse)) = pending.pop() {
        let row = links.get(i)?;
        let index = |v: &Value| usize::try_from(v.as_u64()?).ok().filter(|&j| j < i);
        let goal = &row["goal"];
        if goal[0] != "=" {
            return None;
        }
        match (row["rule"].as_str()?, row["inputs"].as_array()?.as_slice()) {
            ("Eq.trans", [left, right]) => {
                let (a, b) = if reverse {
                    (right, left)
                } else {
                    (left, right)
                };
                pending.push((index(b)?, reverse));
                pending.push((index(a)?, reverse));
            }
            ("Eq.symm", [p]) => pending.push((index(p)?, !reverse)),
            ("Eq.symm" | "Eq.trans", _) => return None,
            (rule, _) => {
                let (from, to) = if reverse {
                    (&goal[3], &goal[2])
                } else {
                    (&goal[2], &goal[3])
                };
                if from != current {
                    return None;
                }
                lines.push(json!({"link":i,"rule":rule,"reverse":reverse,
                    "from":render(from,names,false)?,"to":render(to,names,false)?}));
                current = to;
            }
        }
    }
    (*current == trace["reduced"][3]).then_some(lines)
}

// A selected method has already spent its budget. Project its actual
// postorder proof tree and its exact premise IDs instead of re-running an
// unrestricted search or guessing arguments from the written formula.
fn derived(report: &Value, entry: &Value, names: &Names<'_>) -> Option<Value> {
    let index = usize::try_from(entry["trace"].as_u64()?).ok()?;
    let trace = &report["derivations"][index];
    let root = trace["root"]
        .as_u64()
        .and_then(|n| trace["links"].get(n as usize));
    let method = node(report, &entry["reason"]).filter(|r| r["form"] == "method");
    let mut candidate = if let Some(root) = root {
        let term = root["term"].as_str()?;
        let proof = items(&entry["conditions"]);
        let inputs = proof.iter().map(|c| &c["goal"]).collect::<Vec<_>>();
        let evidence = proof.iter().map(|c| &c["source"]).collect::<Vec<_>>();
        let reference = term.replace("_root_.", "").replace(['«', '»'], "");
        json!({"name":root["rule"],"reference":reference,"term":term,"prerequisites":inputs,
            "evidence":evidence,"remaining":[],"missing":[],"trace":trace})
    } else {
        let blocked = &entry["blockedOn"];
        let missing = render(blocked, names, false)?;
        let mut template = blocked_sum(&trace["reduced"], blocked, names)
            .or_else(|| blocked_product(&trace["reduced"], entry, names))
            .unwrap_or_else(|| {
                json!({
            "name":entry["name"],"term":null,"reference":null,"prerequisites":[blocked],
            "evidence":[null],"remaining":[missing],"missing":[blocked]})
            });
        template["trace"] = trace.clone();
        template
    };
    if let Some(m) = method {
        candidate["method"] = m["value"].clone();
    }
    candidate["verified"] = json!(false);
    candidate["kind"] = json!("derivation");
    candidate["rank"] = json!(1);
    display_fields(&mut candidate, &trace["reduced"], names)?;
    Some(candidate)
}

fn describe(candidate: &mut Value, names: &Names<'_>) -> Option<()> {
    let name = candidate["name"].as_str()?;
    let operands: &[&str] = match name {
        "add_comm" | "mul_comm" => &["a", "b"],
        "add_assoc" | "mul_assoc" => &["a", "b", "c"],
        "le_refl" | "Eq.refl" | "Nat.zero_le" | "add_zero" | "zero_add" | "mul_one" | "one_mul"
        | "sq_nonneg" => &["a"],
        "Set.Subset.refl" => &["A"],
        _ => &[],
    };
    let method = match name {
        "add_comm" => Some("commutativity of addition"),
        "mul_comm" => Some("commutativity of multiplication"),
        "add_assoc" => Some("associativity of addition"),
        "mul_assoc" => Some("associativity of multiplication"),
        _ => None,
    };
    let mut reference = name.to_owned();
    if candidate["kind"] == "theorem" {
        for parameter in operands {
            let term = &candidate["substitutions"][*parameter];
            let operand = render(term, names, false)?;
            reference.push(' ');
            if matches!(term[0].as_str(), Some("reference" | "number")) {
                reference.push_str(&operand);
            } else {
                reference.push_str(&format!("({operand})"));
            }
        }
    }
    for (i, id) in items(&candidate["evidence"]).iter().enumerate() {
        reference.push(' ');
        if let Some(key) = id.as_str() {
            reference.push_str(names.get(key)?);
        } else {
            reference.push_str(&format!("?p{}", i + 1));
        }
    }
    let missing = items(&candidate["missing"])
        .iter()
        .map(|term| render(term, names, false))
        .collect::<Option<Vec<_>>>()?;
    if let Some(method) = method {
        candidate["method"] = json!(method);
    }
    candidate["reference"] = json!(reference);
    candidate["verified"] = json!(false);
    candidate["remaining"] = json!(missing);
    Some(())
}

// A chosen witness is an assignment, not an independent parameter.
// Match both the instantiated binder and the enclosing proof path. A
// witness from the other branch cannot enter this context.
fn witnesses<'a>(
    source: &'a str,
    report: &'a Value,
    entry: &Value,
) -> Option<BTreeMap<&'a str, &'a str>> {
    let mir = &report["resolution"]["mir"];
    let syntax = items(&mir["syntax"])
        .iter()
        .filter_map(|n| Some((n["id"].as_str()?, span(&n["span"])?)))
        .collect::<BTreeMap<_, _>>();
    let mut owners = BTreeMap::new();
    let mut binds = BTreeMap::new();
    let mut terms = BTreeMap::new();
    for edge in items(&mir["edges"]) {
        let (from, to) = (edge["from"].as_str()?, edge["to"].as_str()?);
        match edge["role"].as_str()? {
            "step" | "branch" => {
                owners.insert(to, from);
            }
            "instantiates" => {
                binds.insert(from, to);
            }
            "witness" => {
                terms.insert(from, &edge["to"]);
            }
            _ => (),
        }
    }
    let mut active = std::collections::BTreeSet::new();
    let mut current = entry["step"].as_str()?;
    while let Some(parent) = owners.get(current) {
        if !active.insert(*parent) {
            return None;
        }
        current = parent;
    }
    let mut out = BTreeMap::new();
    let [at, _] = span(&entry["source"])?;
    for (id, expr) in terms {
        if !active.contains(owners.get(id)?) {
            continue;
        }
        let Some(key) = binds.get(id) else { continue };
        if !items(&entry["context"]).iter().any(|k| k == key) {
            continue;
        }
        let [a, b] = *syntax.get(node(report, expr)?["origin"].as_str()?)?;
        if b <= at && out.insert(*key, source.get(a..b)?).is_some() {
            return None;
        }
    }
    Some(out)
}

// A hole outside the indexed signatures may still have a bounded local
// derivation. Spend only the remaining step budget and require the original
// scope and every selected premise. This probe never invokes Lean.
fn probe(source: &str, unit: &str, e: &Value, indexed: &Value) -> Option<(u64, Option<Value>)> {
    let available = indexed["premises"].as_object()?;
    let left = indexed["budget"]
        .as_u64()?
        .checked_sub(indexed["work"].as_u64()?)?;
    if left == 0
        || !e["name"].as_str()?.starts_with('?')
        || !indexed["deferredPremises"].as_object()?.is_empty()
    {
        return None;
    }
    let [a, b] = span(&e["origin"])?;
    let mut changed = source.to_owned();
    if source.get(a..b)? != e["name"].as_str()? {
        return None;
    }
    changed.replace_range(a..b, "automatic reasoning");
    let report = crate::completion::inspect(&changed, unit, left.try_into().ok()?);
    let step = items(&report["completion"]["entries"])
        .iter()
        .find(|step| step["step"] == e["step"] && step["reason"] == e["reason"])?;
    if step["trace"].is_null()
        || ["goal", "context", "premises"]
            .iter()
            .any(|k| step[*k] != e[*k])
    {
        return None;
    }
    let work = step["work"].as_u64()?;
    let candidate = derived(&report, step, &names(&report)).filter(|c| {
        c["term"].is_string()
            && items(&c["trace"]["links"]).iter().all(|r| {
                r["source"]
                    .as_str()
                    .is_none_or(|id| available.contains_key(id))
            })
    });
    Some((work, candidate))
}

fn branch(report: &Value, entry: &Value) -> Option<&'static str> {
    let mir = &report["resolution"]["mir"];
    let parent = |id: &Value| {
        items(&mir["edges"])
            .iter()
            .find(|edge| {
                edge["to"] == *id && matches!(edge["role"].as_str(), Some("step" | "branch"))
            })
            .and_then(|edge| node(report, &edge["from"]))
    };
    let mut owner = parent(&entry["step"])?;
    while owner["kind"] != "branch" {
        owner = parent(&owner["id"])?;
    }
    let action = parent(&owner["id"])?;
    let labels = match action["form"].as_str()? {
        "induction" => ["zero", "succ"],
        "parts" => ["first", "second"],
        "directions" => ["forward", "backward"],
        "cases" => {
            let syntax = |id: &Value| items(&mir["syntax"]).iter().find(|s| s["id"] == *id);
            let cases = syntax(&syntax(&action["origin"])?["children"][0])?;
            let choices = syntax(&cases["children"][3])?;
            if syntax(&choices["children"][0])?["kind"] == "strict" {
                ["lt", "eq"]
            } else {
                ["left", "right"]
            }
        }
        _ => return None,
    };
    labels.get(owner["index"].as_u64()? as usize).copied()
}

fn replacement_view(source: &str, report: &Value, obligation: &Value) -> Option<Value> {
    let selection = obligation.get("replacement")?;
    let key = selection["equality"].as_str()?;
    let proof = node(report, &selection["equality"])?;
    let names = names(report);
    let [start, end] = span(&selection["span"])?;
    let binding = items(&report["resolution"]["mir"]["syntax"])
        .iter()
        .find(|s| s["id"] == proof["origin"])?;
    let [a, b] = span(&binding["span"])?;
    Some(json!({
        "equality":key, "name":source.get(a..b)?, "nameSpan":[a,b],
        "premise":render(&obligation["premises"][key], &names, false)?,
        "direction":selection["direction"], "domain":selection["domain"],
        "occurrence":selection["occurrence"], "count":selection["count"],
        "span":[start,end], "selected":source.get(start..end)?, "path":selection["path"],
        "before":render(&obligation["goal"][2], &names, false)?,
        "after":render(&selection["result"], &names, false)?
    }))
}

pub(super) fn select(
    source: &str,
    unit: &str,
    report: &Value,
    declaration: &str,
    selector: &str,
    search: bool,
    budget: u16,
) -> Result<Value, Fault> {
    let Step {
        entry: e,
        ordinal,
        line,
    } = locate(source, report, declaration, selector)?;
    let names = names(report);
    let chosen_witnesses = witnesses(source, report, e).ok_or_else(unavailable)?;
    let mut assignments = json!({});
    let mut variables = json!({});
    let mut assumptions = json!({});
    let mut context = vec![];
    for key in items(&e["context"]) {
        let row = node(report, key).ok_or_else(unavailable)?;
        let label = row["name"].as_str().ok_or_else(unavailable)?;
        context.push(row);
        if let Some(value) = chosen_witnesses.get(key.as_str().ok_or_else(unavailable)?) {
            assignments[label] = json!(value);
        } else if let Some(prop) = e["premises"].get(key.as_str().ok_or_else(unavailable)?) {
            assumptions[label] = json!(render(prop, &names, false).ok_or_else(unavailable)?);
        } else if row["type"] != "Proof" && row["kind"] == "binder" {
            variables[label] = row["type"].clone();
        }
    }
    let related = items(&report["resolution"]["obligations"])
        .iter()
        .filter(|o| o["step"] == e["step"])
        .collect::<Vec<_>>();
    let definitions = items(&report.get("resolution").unwrap_or(report)["mir"]["nodes"])
        .iter()
        .filter(|n| n["kind"] == "declaration" && n["form"] == "definition")
        .collect::<Vec<_>>();
    let chosen = node(report, &e["reason"]);
    let mut result = json!({
        "revision":report["revision"],"unit":unit,"declaration":declaration,"step":format!("s{ordinal}"),
        "stepId":e["step"],"line":line,"source":e["source"],"origin":e["origin"],
        "reason":e["name"],"reasonId":e["reason"],"goal":render(&e["goal"],&names,false).ok_or_else(unavailable)?,
        "typedGoal":e["goal"],"context":context,"premises":e["premises"],
        "variables":variables,"witnesses":assignments,"assumptions":assumptions,"obligations":holes(report),
        "requirements":related,"definitions":definitions,"diagnostics":report["diagnostics"],
        "verified":false,"completion":e
    });
    if let [item] = related.as_slice() {
        if item.get("replacement").is_some() {
            result["replacement"] =
                replacement_view(source, report, item).ok_or_else(unavailable)?;
        }
    }
    let mut conversions = Vec::new();
    casts(&e["goal"], &names, &mut Vec::new(), &mut conversions).ok_or_else(unavailable)?;
    if !conversions.is_empty() {
        result["casts"] = json!(conversions);
    }
    result["writtenGoal"] = result["goal"].clone();
    if let Ok(reduced) = crate::mir::reduce(&report["resolution"]["mir"], &e["goal"]) {
        if let Some(text) = render(&reduced, &names, false) {
            result["goal"] = json!(text);
            result["resolvedGoal"] = reduced;
        }
    }
    if let Some(label) = branch(report, e) {
        result["branch"] = json!(label);
    }
    if chosen.is_some_and(|r| r["form"] == "method") {
        result["method"] = e["name"].clone();
    }
    // A "since" obligation can fail before the conclusion is attempted.
    // Surface the actual failed condition and its budget. A separate
    // search for the conclusion could hide this unfinished proof.
    let blocked = items(&report["completion"]["entries"]).iter().find(|row| {
        search
            && e["name"] == "since"
            && e["status"] == "unattempted"
            && row["step"] == e["step"]
            && row["name"] == "premise"
            && row["status"] == "failed"
            && row["trace"].is_number()
    });
    let e = if let Some(premise) = blocked {
        result["completion"] = premise.clone();
        premise
    } else {
        e
    };
    if e["trace"].is_number() {
        let found = derived(report, e, &names);
        let status = if e["term"].is_string() {
            "found"
        } else if e["work"] == budget {
            "exhausted"
        } else {
            "unresolved"
        };
        let trace = &report["derivations"][e["trace"].as_u64().ok_or_else(unavailable)? as usize];
        if let Some(details) = super::inequality::describe(trace, &names) {
            result["inequality"] = details;
        }
        if e["name"] == "algebraic normalization" && e["term"].is_string() {
            if let Some(lines) = calculation(trace, &names) {
                result["calculation"] = json!(lines);
            }
        }
        result["completion"]["status"] = json!(status);
        result["completion"]["candidates"] = Value::Array(found.into_iter().collect());
        if search {
            result["candidates"] = result["completion"]["candidates"].clone();
        }
        return Ok(result);
    }
    if search {
        let found = search::search(source, unit, budget).map_err(|_| unavailable())?;
        if found["revision"] != report["revision"] || found["unit"] != unit {
            return Err(unavailable());
        }
        let goal = items(&found["goals"]).iter().find(|g| {
            g["step"] == e["step"] && g["reason"] == e["reason"] && g["name"] == e["name"]
        });
        if let Some(goal) = goal {
            if goal["goal"] != e["goal"] || goal["context"] != e["context"] {
                return Err(unavailable());
            }
            result["completion"] = goal.clone();
        } else if items(&found["diagnostics"]).is_empty() {
            return Err(unavailable());
        } else {
            result["completion"] = json!({"work":0,"budget":budget,"diagnostics":found["diagnostics"],"candidates":[]});
        }
        let mut candidates = items(&result["completion"]["candidates"]).to_vec();
        for candidate in &mut candidates {
            describe(candidate, &names).ok_or_else(unavailable)?;
            display_fields(candidate, &e["goal"], &names).ok_or_else(unavailable)?;
        }
        if candidates.iter().all(|c| !items(&c["missing"]).is_empty()) {
            if let Some((work, candidate)) = probe(source, unit, e, &result["completion"]) {
                result["completion"]["work"] = json!(
                    work + result["completion"]["work"]
                        .as_u64()
                        .ok_or_else(unavailable)?
                );
                if let Some(candidate) = candidate {
                    candidates.insert(0, candidate);
                    for (index, c) in candidates.iter_mut().enumerate() {
                        c["rank"] = json!(index + 1);
                    }
                    result["completion"]["diagnostics"] = json!([]);
                }
            }
        }
        if e["name"].as_str().is_some_and(|s| s.starts_with('?'))
            && candidates.iter().all(|c| !items(&c["missing"]).is_empty())
        {
            if let Some(mut proposal) = partial_chain(&mut result["completion"], &names) {
                display_fields(&mut proposal, &e["goal"], &names).ok_or_else(unavailable)?;
                candidates.insert(0, proposal);
                for (i, c) in candidates.iter_mut().enumerate() {
                    c["rank"] = json!(i + 1);
                }
                result["completion"]["diagnostics"] = json!([]);
            }
        }
        result["completion"]["status"] = json!(if candidates
            .iter()
            .any(|c| items(&c["missing"]).is_empty())
        {
            "found"
        } else if result["completion"]["diagnostics"][0]["code"] == "search.exhausted" {
            "exhausted"
        } else {
            "unresolved"
        });
        result["completion"]["candidates"] = json!(candidates);
        result["candidates"] = Value::Array(candidates);
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn polynomial_calculation_follows_the_proof_in_both_directions() {
        let source = include_str!("../../../../docs/milestones/Polynomials.lath");
        let report = crate::completion::inspect(source, "Rows", 512);
        assert_eq!(report["state"], "pending", "{}", report["diagnostics"]);
        for (i, name) in ["oneRow", "rationalRow"].into_iter().enumerate() {
            let shown = select(source, "Rows", &report, name, "s1", false, 512).unwrap();
            let trace = &report["derivations"][i];
            let lines = shown["calculation"].as_array().unwrap();
            assert!(lines.len() > 2);
            let mut previous = &trace["goal"][2];
            let mut reversed = false;
            for line in lines {
                let row = &trace["links"][line["link"].as_u64().unwrap() as usize];
                assert_eq!(row["rule"], line["rule"]);
                let (from, to) = if line["reverse"] == true {
                    reversed = true;
                    (3, 2)
                } else {
                    (2, 3)
                };
                assert_eq!(previous, &row["goal"][from]);
                previous = &row["goal"][to];
            }
            assert!(reversed);
            assert_eq!(previous, &trace["goal"][3]);
            for pair in lines.windows(2) {
                assert_eq!(pair[0]["to"], pair[1]["from"]);
            }
            assert_eq!(shown["verified"], false);
        }
        let budget = report["derivations"][0]["work"].as_u64().unwrap() as u16;
        let unfinished = crate::completion::inspect(source, "Rows", budget - 1);
        assert_eq!(unfinished["state"], "incomplete");
        assert_eq!(unfinished["derivations"][0]["error"], "derive.exhausted");
        assert!(unfinished["emission"].is_null());
        let shown = select(
            source,
            "Rows",
            &unfinished,
            "oneRow",
            "s1",
            false,
            budget - 1,
        )
        .unwrap();
        assert!(shown.get("calculation").is_none());
        assert_eq!(shown["completion"]["status"], "exhausted");
    }

    #[test]
    fn show_each_cast_with_its_written_operand_and_source_type() {
        let source =
            "lemma casts\nlet n ∈ ℕ\nshow (↑(↑(↑n : ℤ) : ℚ) : ℝ) = (↑2 : ℝ)\nproof\nby ?goal\nend";
        let report = crate::completion::inspect(source, "A", 64);
        let result = select(source, "A", &report, "casts", "s1", false, 64).unwrap();
        let rows = result["casts"].as_array().unwrap();
        assert_eq!(rows.len(), 4);
        for (i, (path, from, to, written)) in [
            (vec![2], "ℚ", "ℝ", "(↑(↑n : ℤ) : ℚ)"),
            (vec![2, 2], "ℤ", "ℚ", "(↑n : ℤ)"),
            (vec![2, 2, 2], "ℕ", "ℤ", "n"),
            (vec![3], "ℕ", "ℝ", "2"),
        ]
        .into_iter()
        .enumerate()
        {
            let operand = &path
                .iter()
                .fold(&result["typedGoal"], |v, i: &usize| &v[*i])[2];
            assert_eq!(
                rows[i],
                json!({"path":path,"from":from,"to":to,"written":written,"operand":operand})
            );
        }
    }

    #[test]
    fn unique_local_selectors_and_open_context() {
        let source = include_str!("../../../../examples/strict_bound.lath")
            .replace("by hab", "by ?first")
            .replace("by hbc", "by ?last")
            .replace('\n', "\r\n");
        let report = crate::completion::inspect(&source, "A", 64);
        for selector in ["s1", "line:8", "?first"] {
            let Ok(result) = select(&source, "A", &report, "strict_bound", selector, true, 64)
            else {
                panic!("missing selector {selector}")
            };
            assert_eq!(result["goal"], "a ≤ b");
            assert_eq!(result["assumptions"]["hab"], "a ≤ b");
            assert_eq!(result["variables"]["b"], "ℝ");
            assert_eq!(result["candidates"][0]["reference"], "hab");
            assert_eq!(result["candidates"][0]["verified"], false);
            assert_eq!(result["obligations"][1]["ref"], "strict_bound.s2");
        }
        assert!(locate(&source, &report, "other", "s1").is_err());
        let duplicate = source.replace("?last", "?first");
        let report = crate::completion::inspect(&duplicate, "A", 64);
        assert!(locate(&duplicate, &report, "strict_bound", "?first").is_err());
        let swap = "theorem swap\nlet x, y ∈ ℝ\nshow x + y = y + x\nproof\nby ?reason\nend";
        let report = crate::completion::inspect(swap, "A", 64);
        let result = select(swap, "A", &report, "swap", "?reason", true, 64).unwrap();
        let first = &result["candidates"][0];
        assert_eq!(first["reference"], "add_comm x y");
        assert_eq!(first["remaining"], json!([]));
        assert_eq!(first["method"], "commutativity of addition");
        let larger = include_str!("../../../../examples/larger.lath");
        let report = crate::completion::inspect(larger, "A", 64);
        let candidate = select(larger, "A", &report, "larger", "s1", true, 64).unwrap();
        assert_eq!(candidate["variables"], json!({"x":"ℝ"}));
        assert_eq!(candidate["witnesses"], json!({"y":"x + 1"}));
        assert_eq!(candidate["goal"], "x < x + 1");
        assert_eq!(candidate["candidates"][0]["reference"], "lt_add_one x");
        assert_eq!(candidate["candidates"][0]["method"], "adding one");
        assert_eq!(
            candidate["completion"]["work"],
            report["completion"]["entries"][0]["work"]
        );
        assert_eq!(candidate["candidates"][0]["verified"], false);
        let simple="theorem next_real\n  let x ∈ ℝ\n  show x < x + 1\nproof\n  clearly x < x + 1  -- preserve me\nend\n";
        for limit in [0, 512] {
            let report = crate::completion::inspect(simple, "A", limit);
            let candidate = select(simple, "A", &report, "next_real", "s1", true, limit).unwrap();
            assert_eq!(candidate["goal"], "x < x + 1");
            assert_eq!(candidate["variables"], json!({"x":"ℝ"}));
            assert_eq!(candidate["assumptions"], json!({}));
            if limit == 0 {
                assert_eq!(candidate["candidates"], json!([]));
            } else {
                assert_eq!(candidate["candidates"][0]["reference"], "lt_add_one x");
            }
        }
        let induction = include_str!("../../../../examples/step_bound.lath")
            .replace("monotonicity of the successor", "?ih");
        let report = crate::completion::inspect(&induction, "A", 512);
        let candidate = select(&induction, "A", &report, "step_bound", "?ih", true, 512).unwrap();
        assert_eq!(
            candidate["candidates"][0]["reference"],
            "Nat.succ_le_succ ih"
        );
        assert_eq!(candidate["assumptions"]["ih"], "k ≤ k + 1");
        let chain="theorem chain\nlet a, b, c : ℝ\nassume hab : a ≤ b\nassume hbc : b < c\nshow a < c\nproof\nby ?join\nend";
        let report = crate::completion::inspect(chain, "A", 512);
        let candidate = select(chain, "A", &report, "chain", "?join", true, 512).unwrap();
        assert_eq!(
            candidate["candidates"][0]["reference"],
            "lt_of_le_of_lt hab hbc"
        );
        let split = include_str!("../../../../examples/split_bound.lath");
        let report = crate::completion::inspect(split, "A", 512);
        for (selector, arm) in [("s1", "lt"), ("s3", "eq")] {
            let shown = select(split, "A", &report, "split_bound", selector, true, 512).unwrap();
            assert_eq!(shown["branch"], arm);
            assert_eq!(shown["assumptions"]["heq"].is_string(), arm == "eq");
        }
        let defined = include_str!("../../../../examples/successor.lath");
        let report = crate::completion::inspect(defined, "A", 512);
        let shown = select(defined, "A", &report, "bump_larger", "s2", true, 512).unwrap();
        assert_eq!(shown["writtenGoal"], "x + 1 = bump x");
        assert_eq!(shown["goal"], "x + 1 = x + 1");
        assert_eq!(shown["candidates"][0]["reference"], "rfl");
        let first = &candidate["candidates"][0];
        assert_eq!(first["evidenceNames"], json!(["hab", "hbc"]));
        assert_eq!(first["bindings"], json!({"a":"a","b":"b","c":"c"}));
        let one = chain.replace("assume hbc : b < c\n", "");
        let report = crate::completion::inspect(&one, "A", 512);
        let candidate = select(&one, "A", &report, "chain", "?join", true, 512).unwrap();
        assert_eq!(
            candidate["candidates"][0]["reference"],
            "lt_of_le_of_lt hab ?p2"
        );
        assert_eq!(candidate["candidates"][0]["remaining"], json!(["b < c"]));
        let inc = "theorem inc\nlet p, q : ℝ\nshow p < p + q\nproof\nclearly p < p + q\nend";
        let report = crate::completion::inspect(inc, "A", 512);
        let candidate = select(inc, "A", &report, "inc", "s1", true, 512).unwrap();
        assert_eq!(
            candidate["candidates"][0]["reference"],
            "lt_add_of_pos_right p ?p1"
        );
        assert_eq!(candidate["candidates"][0]["remaining"], json!(["0 < q"]));
    }
}
