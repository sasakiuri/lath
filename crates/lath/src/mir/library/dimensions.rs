//! Dimension checks for direct applications of local finite-family definitions.
//! Import signatures and computed bounds still belong to Lean.

use super::{finite::upper, parameters::inner, Domain, Failure, Graph, Result, Scope};
use std::collections::HashMap;

pub(in crate::mir) struct Signature {
    arity: usize,
    inputs: Vec<(usize, Bound)>,
    result: Option<Bound>,
}

enum Bound {
    Literal(usize),
    Parameter(usize),
}

fn argument(g: &Graph, arguments: &[usize], position: usize) -> Option<usize> {
    let &field = arguments.get(1..arguments.len() - 1)?.get(position)?;
    if position == 0 {
        Some(field)
    } else {
        g.one(field, "judgment")
    }
}

impl Bound {
    fn substitute(&self, g: &Graph, arguments: &[usize]) -> Option<usize> {
        match self {
            Self::Literal(node) => Some(*node),
            Self::Parameter(slot) => Some(inner(g, argument(g, arguments, *slot)?)),
        }
    }
}

pub(super) fn register(g: &mut Graph, scope: &Scope, id: &str, claim: usize, result: usize) {
    let binders = g.all(claim, "libraryBinder");
    if binders.is_empty() {
        return;
    }
    let mut parameters = HashMap::new();
    let mut inputs = Vec::new();
    let bound = |node: usize, params: &HashMap<&str, usize>| {
        let n = inner(g, node);
        if g.kind(n) == "NUM" {
            Some(Bound::Literal(n))
        } else {
            params.get(g.text(n)).copied().map(Bound::Parameter)
        }
    };
    for (position, &binder) in binders.iter().enumerate() {
        let fields = g.children(binder);
        // A hidden parameter changes the correspondence between slots and
        // arguments. Never guess that correspondence for an imported type.
        if g.text(fields[0]) != "let" {
            return;
        }
        let name = g.text(fields[1]);
        let Some((key, _)) = scope.get(name) else {
            return;
        };
        match g.library_types.get(key) {
            Some(Domain::Natural) => {
                parameters.insert(name, position);
            }
            Some(&Domain::Family(n)) => {
                if let Some(size) = bound(n, &parameters) {
                    inputs.push((position, size));
                }
            }
            _ => {}
        }
    }
    let result = match g.children(inner(g, result)) {
        [domain, arrow] if g.kind(*arrow) == "consequence" => {
            upper(g, scope, id, *domain).and_then(|n| bound(n, &parameters))
        }
        _ => None,
    };
    if !inputs.is_empty() || result.is_some() {
        g.library_types.insert(
            id.to_owned(),
            Domain::Function(Signature {
                arity: binders.len(),
                inputs,
                result,
            }),
        );
    }
}

fn actual(g: &Graph, scope: &Scope, value: usize) -> Option<usize> {
    let mut node = inner(g, value);
    while g.one(node, "typeNote").is_some() {
        node = inner(g, g.children(node)[1]);
    }
    let (head, args) = match g.children(node) {
        [] => (node, None),
        [name, arguments] if g.kind(*arguments) == "arguments" => {
            (*name, Some(g.children(*arguments)))
        }
        _ => return None,
    };
    let (key, _) = scope.get(g.text(head))?;
    match (g.library_types.get(key)?, args) {
        (&Domain::Family(size), None) => Some(inner(g, size)),
        (Domain::Function(signature), Some(fields)) if fields.len() == signature.arity + 2 => {
            signature.result.as_ref()?.substitute(g, fields)
        }
        _ => None,
    }
}

pub(super) fn check(g: &Graph, scope: &Scope, head: usize, args: &[usize]) -> Result<()> {
    let Some((key, _)) = scope.get(g.text(head)) else {
        return Ok(());
    };
    let Some(Domain::Function(signature)) = g.library_types.get(key) else {
        return Ok(());
    };
    for (position, bound) in &signature.inputs {
        let Some(node) = argument(g, args, *position) else {
            continue;
        };
        let (Some(expected), Some(actual)) = (bound.substitute(g, args), actual(g, scope, node))
        else {
            continue;
        };
        // Compound bounds may be definitionally equal. Elaborate those in
        // the project. A literal conflict needs no arithmetic or search.
        if g.kind(expected) == "NUM"
            && g.kind(actual) == "NUM"
            && g.text(expected).trim_start_matches('0') != g.text(actual).trim_start_matches('0')
        {
            return Err(Failure {
                node,
                code: "family.dimension",
                dimensions: Some([expected, actual]),
            });
        }
    }
    Ok(())
}
