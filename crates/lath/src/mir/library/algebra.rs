//! A bounded choice of multiplicative structures over a named carrier.
//! Every product and law projects from a concrete binder. In particular,
//! changing local instance priority cannot change the chosen multiplication.

use super::{bind, expression, parameters::Parameters, quote, reject, text, Graph, Result, Scope};
use serde_json::json;

pub(super) const STRUCTURES: [(&str, &str); 4] = [
    ("commutative semigroup", "_root_.CommSemigroup"),
    ("commutative monoid", "_root_.CommMonoid"),
    ("semigroup", "_root_.Semigroup"),
    ("monoid", "_root_.Monoid"),
];

// The local spelling, the field on the structure, explicit arity, needs a unit.
pub(super) const MEMBERS: [(&str, &str, usize, bool); 6] = [
    ("operation", "mul", 2, false),
    ("associativity", "mul_assoc", 3, false),
    ("commutativity", "mul_comm", 2, false),
    ("identity", "one", 0, true),
    ("leftIdentity", "one_mul", 1, true),
    ("rightIdentity", "mul_one", 1, true),
];

pub(super) fn selected(g: &Graph, scope: &Scope) -> Option<String> {
    scope
        .values()
        .find_map(|(id, _)| (g.row(id)["algebra"]["selected"] == true).then(|| id.clone()))
}

pub(super) fn group(
    g: &mut Graph,
    scope: &mut Scope,
    owner: &str,
    group: usize,
    parameters: &Parameters,
) -> Result<String> {
    if selected(g, scope).is_some() {
        return reject(group, "algebra.group");
    }
    let structures = g.all(group, "algebraStructure");
    let choice = g.one(group, "operationChoice").map(|n| g.children(n)[2]);
    let chosen = match choice {
        None if structures.len() > 1 => return reject(group, "algebra.ambiguous"),
        Some(name) => text(g, name),
        None => text(g, g.children(structures[0])[1]),
    };
    let mut code = String::new();
    let mut selection = None;
    for n in structures {
        let c = g.children(n).to_vec();
        let kind = g.words(c[0]);
        let (_, class) = STRUCTURES.iter().find(|(k, _)| *k == kind).unwrap();
        let commutative = kind.starts_with("commutative ");
        let monoid = kind.ends_with("monoid");
        let carrier = text(g, c[3]);
        if !parameters.carrier(&carrier) {
            return reject(c[3], "algebra.carrier");
        }
        let carrier_id = scope.get(&carrier).unwrap().0.clone();
        let active = chosen == g.text(c[1]);
        let argument = g.record(n, "argument", json!({"form":"algebra","selected":active}));
        g.edge(owner, "argument", &argument);
        g.reference(&argument, c[3], scope);
        let name = bind(g, scope, &argument, c[1], "operation")?;
        let id = &scope.get(g.text(c[1])).unwrap().0;
        let laws: Vec<_> = MEMBERS
            .iter()
            .filter(|(law, _, arity, unit)| {
                *law != "operation"
                    && *arity > 0
                    && (monoid || !unit)
                    && (commutative || *law != "commutativity")
            })
            .map(|(law, field, _, _)| json!({"name":law,"field":field}))
            .collect();
        g.row_mut(id)["algebra"] = json!({
            "structure":class.trim_start_matches("_root_."),
            "carrier":carrier_id, "selected":active, "operation":"mul",
            "laws":laws, "hasIdentity":monoid, "commutative":commutative
        });
        if monoid {
            g.row_mut(id)["algebra"]["extends"] = json!(if commutative {
                "CommSemigroup"
            } else {
                "Semigroup"
            });
            g.row_mut(id)["algebra"]["identity"] = json!("one");
        }
        let carrier = quote(&carrier);
        if active {
            selection = Some(argument);
            code.push_str(&format!(" [{name} : {class} {carrier}]"));
        } else {
            code.push_str(&format!(" ({name} : {class} {carrier})"));
        }
    }
    if let Some(node) = choice {
        let Some(argument) = selection else {
            return reject(node, "algebra.choice");
        };
        g.reference(&argument, node, scope);
    }
    Ok(code)
}

fn project(g: &mut Graph, owner: &str, node: usize, id: &str, member: &str) -> Result<String> {
    let row = g.row(id);
    let Some(data) = row.get("algebra") else {
        return reject(node, "algebra.structure");
    };
    let (_, field, _, unit) = MEMBERS.iter().find(|(law, ..)| member == *law).unwrap();
    if member == "commutativity" && data["commutative"] != true {
        return reject(node, "algebra.commutativity");
    }
    if *unit && data["hasIdentity"] != true {
        return reject(node, "algebra.identity");
    }
    let name = row["name"].as_str().unwrap();
    let code = format!("{}.{field}", quote(name));
    let entry = json!({"form":member, "field":field, "structure":id,
        "carrier":data["carrier"], "status":"pending"});
    let key = g.record(node, "algebraUse", entry);
    g.edge(owner, "uses", &key);
    g.edge(&key, "refers", id);
    Ok(code)
}

pub(super) fn identity(g: &mut Graph, scope: &Scope, owner: &str, n: usize) -> Result<String> {
    match selected(g, scope) {
        Some(key) => project(g, owner, n, &key, "identity"),
        None => Ok(text(g, n)),
    }
}

pub(super) fn product(
    g: &mut Graph,
    scope: &Scope,
    owner: &str,
    c: &[usize],
    id: &str,
) -> Result<String> {
    // Build the prefix once, including for a long left-associative product.
    let mut code = String::new();
    for &tail in &c[1..] {
        let op = g.children(tail)[0];
        if g.text(op) != "*" {
            return reject(op, "algebra.grouping");
        }
        let mul = project(g, owner, op, id, "operation")?;
        code.push_str(&format!("({mul} "));
    }
    code.push_str(&expression(g, scope, owner, c[0])?);
    for &tail in &c[1..] {
        code.push(' ');
        code.push_str(&expression(g, scope, owner, g.children(tail)[1])?);
        code.push(')');
    }
    Ok(code)
}

pub(super) fn member(g: &mut Graph, scope: &Scope, owner: &str, n: usize) -> Result<String> {
    let c = g.children(n).to_vec();
    let Some((key, _)) = scope.get(g.text(c[0])) else {
        return reject(c[0], "scope.unknown");
    };
    let member = g.words(c[2]);
    let (_, _, arity, _) = MEMBERS.iter().find(|(law, ..)| member == *law).unwrap();
    let mut head = project(g, owner, c[2], key, &member)?;
    g.reference(owner, c[0], scope);
    // The explicit form and the infix form must round trip independently.
    if matches!(member.as_str(), "operation" | "identity") {
        head.insert(0, '@');
    }
    if c.len() == 3 {
        return Ok(head);
    }
    let args = g.children(c[3]).to_vec();
    if args.len() != arity + 2 {
        return reject(c[3], "algebra.arity");
    }
    let mut code = format!("({head}");
    for &arg in &args[1..args.len() - 1] {
        let value = if g.kind(arg) == "nextArgument" {
            g.one(arg, "judgment").unwrap()
        } else {
            arg
        };
        code.push(' ');
        code.push_str(&expression(g, scope, owner, value)?);
    }
    Ok(format!("{code})"))
}
