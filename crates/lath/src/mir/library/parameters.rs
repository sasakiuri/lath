//! Early application diagnostics for locally bound abstract types.
//! Unknown imports and dependent types still need project elaboration.

use super::{reject, Graph, Result};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Eq, PartialEq)]
enum Type {
    Domain(String),
    Arrow(Box<Type>, Box<Type>),
}

#[derive(Default)]
pub(super) struct Parameters {
    types: BTreeSet<String>,
    terms: BTreeMap<String, Type>,
}

// The parser retains precedence levels and parentheses in the source view.
// Follow only transparent wrappers. In particular, a cast is not a grouping.
pub(super) fn inner(g: &Graph, mut n: usize) -> usize {
    loop {
        match g.children(n) {
            [child] => n = *child,
            [open, value, close] if g.text(*open) == "(" && g.text(*close) == ")" => n = *value,
            _ => return n,
        }
    }
}

// Follow the written codomain through function arrows. An imported
// operation on real numbers can have no executable code, even when this
// module contains no sum. A real input alone says nothing about the result.
pub(super) fn real_result(g: &Graph, annotation: usize) -> bool {
    let mut result = inner(g, annotation);
    while let [_, tail] = *g.children(result) {
        if g.kind(tail) != "consequence" {
            return false;
        }
        result = inner(g, g.one(tail, "judgment").unwrap());
    }
    g.text(result) == "ℝ"
}

impl Parameters {
    pub(super) fn carrier(&self, name: &str) -> bool {
        self.types.contains(name)
    }

    fn signature(&self, g: &Graph, n: usize) -> Option<Type> {
        let node = inner(g, n);
        if self.types.contains(g.text(node)) {
            return Some(Type::Domain(g.text(node).to_owned()));
        }
        match g.children(node) {
            [left, right] if g.kind(*right) == "consequence" => Some(Type::Arrow(
                Box::new(self.signature(g, *left)?),
                Box::new(self.signature(g, g.one(*right, "judgment")?)?),
            )),
            _ => None,
        }
    }

    pub(super) fn bind(&mut self, g: &Graph, name: usize, annotation: usize) {
        let node = inner(g, annotation);
        let is_type = g.text(node) == "Type"
            || matches!(g.children(node), [t, args] if g.text(*t) == "Type" && g.kind(*args) == "arguments");
        if is_type {
            self.types.insert(g.text(name).to_owned());
        } else if let Some(ty) = self.signature(g, annotation) {
            self.terms.insert(g.text(name).to_owned(), ty);
        }
    }

    fn infer<'a>(&'a self, g: &Graph, n: usize) -> Result<Option<&'a Type>> {
        let node = inner(g, n);
        let [head, args] = g.children(node) else {
            return Ok(self.terms.get(g.text(node)));
        };
        if g.kind(*args) != "arguments" {
            return Ok(None);
        }
        let mut current = self.terms.get(g.text(*head));
        let fields = g.children(*args);
        for &arg in &fields[1..fields.len() - 1] {
            let value = if g.kind(arg) == "nextArgument" {
                g.one(arg, "judgment").unwrap()
            } else {
                arg
            };
            let observed = self.infer(g, value)?;
            match current {
                Some(Type::Arrow(domain, result)) => {
                    if observed.is_some_and(|ty| ty != domain.as_ref()) {
                        return reject(value, "type.mismatch");
                    }
                    current = Some(result);
                }
                Some(Type::Domain(_)) => return reject(node, "type.mismatch"),
                None => {}
            }
        }
        Ok(current)
    }

    pub(super) fn check(&self, g: &Graph, result: usize, body: usize) -> Result<()> {
        if let (Some(want), Some(actual)) = (self.signature(g, result), self.infer(g, body)?) {
            if &want != actual {
                return reject(body, "type.mismatch");
            }
        }
        Ok(())
    }
}
