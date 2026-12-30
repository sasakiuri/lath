//! Dimension checks for direct applications of local finite-family definitions.
//! Import signatures and computed bounds still belong to Lean.

use super::{finite, parameters::inner, Domain, Failure, Graph, Mismatch, Result, Scope};
use std::collections::HashMap;

type Shape = Vec<Option<Bound>>;

pub(in crate::mir) struct Signature {
    arity: usize,
    inputs: Vec<(usize, Input)>,
    result: Shape,
}

enum Input {
    Index(Option<Bound>),
    Family(Shape),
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
            Some(&Domain::Index(n)) => inputs.push((position, Input::Index(bound(n, &parameters)))),
            Some(Domain::Family(sizes)) => {
                let shape = sizes.iter().map(|&n| bound(n, &parameters)).collect();
                inputs.push((position, Input::Family(shape)));
            }
            _ => {}
        }
    }
    let result: Vec<_> = finite::bounds(g, scope, id, result)
        .into_iter()
        .map(|n| bound(n, &parameters))
        .collect();
    if !inputs.is_empty() || !result.is_empty() {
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

fn actual(g: &Graph, scope: &Scope, value: usize, axis: usize) -> Option<usize> {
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
    let supplied = args.map_or(0, |a| a.len() - 2);
    match g.library_types.get(key)? {
        Domain::Family(sizes) => Some(inner(g, *sizes.get(supplied + axis)?)),
        Domain::Function(signature) => {
            let offset = supplied.checked_sub(signature.arity)?;
            signature
                .result
                .get(offset + axis)?
                .as_ref()?
                .substitute(g, args?)
        }
        _ => None,
    }
}

fn check_shape(
    g: &Graph,
    scope: &Scope,
    node: usize,
    args: &[usize],
    bounds: &Shape,
) -> Result<()> {
    for (axis, bound) in bounds.iter().enumerate() {
        let size = bound.as_ref().and_then(|b| b.substitute(g, args));
        let (Some(expected), Some(actual)) = (size, actual(g, scope, node, axis)) else {
            continue;
        };
        // Computed bounds may be definitionally equal. Only distinct
        // literals give a conflict here without further elaboration.
        if g.kind(expected) == "NUM"
            && g.kind(actual) == "NUM"
            && g.text(expected).trim_start_matches('0') != g.text(actual).trim_start_matches('0')
        {
            return Err(Failure {
                node,
                code: "family.dimension",
                dimensions: Some(Mismatch {
                    expected,
                    actual,
                    axis: (bounds.len() > 1).then_some(axis + 1),
                }),
            });
        }
    }
    Ok(())
}

pub(super) fn check(g: &Graph, scope: &Scope, head: usize, args: &[usize]) -> Result<()> {
    let Some((key, _)) = scope.get(g.text(head)) else {
        return Ok(());
    };
    let signature = match g.library_types.get(key) {
        Some(Domain::Family(sizes)) => {
            for (slot, &size) in sizes.iter().enumerate() {
                let Some(node) = argument(g, args, slot) else {
                    break;
                };
                finite::check_index(g, scope, node, Some(size))?;
            }
            return Ok(());
        }
        Some(Domain::Function(signature)) => signature,
        _ => return Ok(()),
    };

    let size = |bound: &Option<Bound>| bound.as_ref().and_then(|b| b.substitute(g, args));
    for (slot, input) in &signature.inputs {
        let Some(node) = argument(g, args, *slot) else {
            break;
        };
        match input {
            Input::Index(bound) => finite::check_index(g, scope, node, size(bound))?,
            Input::Family(shape) => check_shape(g, scope, node, args, shape)?,
        }
    }
    // A function returning a finite family can also be applied directly
    // to an index, as in row(m, n, A, i, j). Do not skip that final slot.
    for (i, bound) in signature.result.iter().enumerate() {
        let Some(node) = argument(g, args, signature.arity + i) else {
            break;
        };
        finite::check_index(g, scope, node, size(bound))?;
    }
    Ok(())
}
