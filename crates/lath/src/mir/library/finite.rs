//! Finite families have positions, including repeated values. An ordinary
//! Lean numeral at type Fin n can wrap modulo n. Literal subscripts instead
//! construct a position with an explicit proof of its upper bound.

use super::{
    bind, expression, parameters::inner, reference, reject, Domain, Failure, Graph, Result, Scope,
};
use serde_json::json;

pub(super) fn domain(g: &mut Graph, scope: &Scope, owner: &str, n: usize) -> Result<String> {
    let Some(args) = g.one(n, "arguments") else {
        return reject(n, "index.bound");
    };
    let [_, upper, _] = *g.children(args) else {
        return reject(args, "index.bound");
    };
    let id = g.record(
        n,
        "expression",
        json!({"form":"finiteType","status":"pending",
        "finite":{"lower":0,"upper":g.origin(upper)}}),
    );
    g.edge(owner, "expression", &id);
    let bound = expression(g, scope, &id, upper)?;
    Ok(format!("(_root_.Fin {bound})"))
}

fn upper(g: &Graph, scope: &Scope, id: &str, domain: usize) -> Option<usize> {
    let [head, args] = *g.children(inner(g, domain)) else {
        return None;
    };
    let is_fin = scope.get(g.text(head)).map_or_else(
        || g.text(head) == "Fin",
        |(k, _)| (k == id && g.text(head) == "Fin") || g.row(k)["external"] == "Fin",
    );
    if !is_fin || g.kind(args) != "arguments" {
        return None;
    }
    let [_, bound, _] = *g.children(args) else {
        return None;
    };
    Some(bound)
}

// Keep each successive finite domain in order. Applying one argument to
// a matrix leaves its column domain, applying two leaves the entry type.
pub(super) fn bounds(g: &Graph, scope: &Scope, id: &str, annotation: usize) -> Vec<usize> {
    let mut result = Vec::new();
    let mut ty = inner(g, annotation);
    while let [domain, tail] = *g.children(ty) {
        if g.kind(tail) != "consequence" {
            break;
        }
        let Some(size) = upper(g, scope, id, domain) else {
            break;
        };
        result.push(size);
        ty = inner(g, g.one(tail, "judgment").unwrap());
    }
    result
}

// The annotation is resolved in the scope where it was written. Keep the
// bound on the identity of the binding, never on the spelling of its name.
pub(super) fn family(g: &mut Graph, scope: &Scope, id: &str, annotation: usize) {
    let ty = inner(g, annotation);
    if g.text(ty) == "ℕ" {
        g.library_types.insert(id.into(), Domain::Natural);
        return;
    }
    if let Some(bound) = upper(g, scope, id, ty) {
        g.library_types.insert(id.into(), Domain::Index(bound));
        return;
    }
    let [domain, consequence] = *g.children(ty) else {
        return;
    };
    let dimensions = bounds(g, scope, id, ty);
    let Some(&upper) = dimensions.first() else {
        return;
    };
    g.library_types
        .insert(id.into(), Domain::Family(dimensions));
    let element = g.one(consequence, "judgment").unwrap();
    let top = inner(g, upper);
    let literal = (g.kind(top) == "NUM").then(|| g.text(top));
    let data = json!({"domain":g.origin(domain),"upper":g.origin(upper),
        "lower":0,"size":literal,"element":g.origin(element)});
    g.row_mut(id)["finite"] = data;
}

pub(super) fn sum(g: &mut Graph, scope: &Scope, owner: &str, n: usize) -> Result<String> {
    let c = g.children(n);
    let (name, upper, body) = (c[1], c[3], *c.last().unwrap());
    let id = g.record(
        n,
        "expression",
        json!({"form":"finiteSum","status":"pending"}),
    );
    g.edge(owner, "expression", &id);
    // Evaluate the bound outside the scope of the new index.
    let bound = expression(g, scope, &id, upper)?;
    let mut nested = scope.clone();
    let x = bind(g, &mut nested, &id, name, "index")?;
    let index = &nested.get(g.text(name)).unwrap().0;
    g.library_types.insert(index.clone(), Domain::Index(upper));
    let summand = expression(g, &nested, &id, body)?;
    let data = json!({"index":index,"lower":0,"upper":g.origin(upper),
        "body":g.origin(body),"operator":"Finset.sum","domain":"Fin"});
    g.row_mut(&id)["finite"] = data;
    Ok(format!(
        "(_root_.Finset.sum _root_.Finset.univ (fun {x} : (_root_.Fin {bound}) => {summand}))"
    ))
}

pub(super) fn check_index(
    g: &Graph,
    scope: &Scope,
    arg: usize,
    upper: Option<usize>,
) -> Result<()> {
    // Do not silently elaborate x(3) as x(0) for x : Fin 3 → A.
    let mut node = inner(g, arg);
    while g.one(node, "typeNote").is_some() {
        node = inner(g, g.children(node)[1]);
    }
    if matches!(g.kind(node), "NUM" | "quantity" | "factors") {
        return reject(arg, "index.proof");
    }
    // Lean can coerce Fin a through Nat into Fin b, reducing modulo b.
    // A direct use must preserve the bound. Explicit embeddings such as
    // Fin.castSucc supply a new position which the project must check.
    let Some((binding, _)) = scope.get(g.text(node)) else {
        return Ok(());
    };
    match (g.library_types.get(binding), upper) {
        (Some(Domain::Natural), _) => reject(arg, "index.proof"),
        (Some(&Domain::Index(bound)), Some(size)) => same_bound(g, arg, size, bound),
        _ => Ok(()),
    }
}

fn same_bound(g: &Graph, node: usize, expected: usize, actual: usize) -> Result<()> {
    let expected = inner(g, expected);
    let actual = inner(g, actual);
    if expected == actual || g.words(expected) == g.words(actual) {
        return Ok(());
    }
    Err(Failure {
        node,
        code: "index.dimension",
        dimensions: Some(super::Mismatch {
            expected,
            actual,
            axis: None,
        }),
    })
}

pub(super) fn access(g: &mut Graph, scope: &Scope, owner: &str, n: usize) -> Result<String> {
    let items = g.children(n);
    let (head, position) = (items[0], items[2]);
    let proof = (items.len() == 6).then(|| items[4]);
    let Some((key, _)) = scope.get(g.text(head)) else {
        return reject(head, "scope.unknown");
    };
    let family = &g.row(key)["finite"];
    if family.get("element").is_none() {
        return reject(head, "index.family");
    }
    let value = inner(g, position);
    if g.kind(value) == "NUM" {
        if let Some(size) = family["size"].as_str() {
            let size = size.trim_start_matches('0');
            let i = g.text(value).trim_start_matches('0');
            if (i.len(), i) >= (size.len(), size) {
                return reject(position, "index.outOfRange");
            }
        } else if proof.is_none() {
            return reject(position, "index.proof");
        }
    }
    let data = json!({"family":key,"index":g.origin(position),"upper":family["upper"],
        "lower":0,"element":family["element"],"proof":proof.map(|h| g.origin(h))});
    let id = g.record(
        n,
        "expression",
        json!({"form":"finiteAccess","status":"pending","finite":data}),
    );
    g.edge(owner, "expression", &id);
    let name = reference(g, scope, &id, head)?;
    let (arg, reason) = if let Some(h) = proof {
        (
            expression(g, scope, &id, position)?,
            reference(g, scope, &id, h)?,
        )
    } else {
        (
            g.text(position).to_owned(),
            "(_root_.of_decide_eq_true rfl)".to_owned(),
        )
    };
    Ok(format!("({name} (_root_.Fin.mk {arg} {reason}))"))
}
