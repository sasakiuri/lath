//! Instantiate local abbreviations by lexical renaming. An application of
//! an abbreviation can only pass bound variables, never a source fragment.

use super::{reject, Result};
use serde_json::{json, Value};
use std::collections::HashMap;

type Id = usize;

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub(super) enum Form {
    Reference(String, Vec<Id>),
    Variable(usize),
    Sort(Id),
    Natural(String),
    StringLiteral(String),
    Apply,
    Project(String, u32),
    Bind(&'static str, String, String),
    Local(String, bool),
    Abbreviation(Vec<usize>),
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
struct Term {
    form: Form,
    inputs: Vec<Id>,
}

impl Term {
    fn row(&self) -> Value {
        let args = &self.inputs;
        match &self.form {
            Form::Reference(name, levels) => json!(["reference", name, levels]),
            Form::Variable(i) => json!(["variable", i]),
            Form::Sort(u) => json!(["sort", u]),
            Form::Natural(n) => json!(["natural", n]),
            Form::StringLiteral(s) => json!(["string", s]),
            Form::Apply => json!(["apply", args[0], args[1]]),
            Form::Project(name, i) => json!(["project", name, i, args[0]]),
            Form::Bind(kind, name, mode) => json!([kind, name, mode, args[0], args[1]]),
            Form::Local(name, nd) => json!(["local", name, nd, args[0], args[1], args[2]]),
            Form::Abbreviation(_) => unreachable!("abbreviations are local to the manuscript"),
        }
    }
}

// Empty renaming means the identity. Item zero always denotes the
// innermost variable. A binder changes the last operand's scope only.
#[derive(Debug, Clone, Hash, PartialEq, Eq)]
struct Use {
    id: Id,
    indices: Vec<usize>,
}

impl Use {
    fn rename(&self, i: usize) -> usize {
        self.indices.get(i).copied().unwrap_or(i)
    }

    fn inputs(&self, term: &Term) -> Vec<Self> {
        term.inputs
            .iter()
            .enumerate()
            .map(|(k, &id)| {
                let indices = match &term.form {
                    Form::Abbreviation(args) => args.iter().map(|&v| self.rename(v)).collect(),
                    Form::Bind(..) | Form::Local(..) if k + 1 == term.inputs.len() => {
                        std::iter::once(0)
                            .chain(self.indices.iter().map(|x| x + 1))
                            .collect()
                    }
                    _ => self.indices.clone(),
                };
                // Trailing identities would otherwise force a fresh expansion
                // at every depth of a closed or identically renamed expression.
                let mut item = Use { id, indices };
                while !item.indices.is_empty()
                    && item.indices.last() == Some(&(item.indices.len() - 1))
                {
                    item.indices.pop();
                }
                item
            })
            .collect()
    }
}

#[derive(Default)]
pub(super) struct Local {
    terms: Vec<(Term, usize)>,
}

#[derive(Default)]
pub(super) struct Resolved {
    ids: HashMap<Term, Id>,
    pub rows: Vec<Value>,
    pub origins: Vec<[usize; 2]>,
}

impl Local {
    pub fn add(&mut self, syntax: usize, form: Form, inputs: Vec<Id>) -> Id {
        let id = self.terms.len();
        self.terms.push((Term { form, inputs }, syntax));
        id
    }

    /// Use a heap stack even for a long chain of individually small
    /// abbreviations. A distinct renaming must get a separate expansion.
    pub fn resolve(
        &self,
        roots: &[Id],
        syntax: &[crate::parser::Syntax],
        result: &mut Resolved,
    ) -> Result<Vec<Id>> {
        let mut memo = HashMap::<Use, Id>::new();
        let keys: Vec<_> = roots
            .iter()
            .map(|&id| Use {
                id,
                indices: vec![],
            })
            .collect();
        let mut work = keys.clone();
        let mut budget = 8_000_000usize;
        while let Some(current) = work.pop() {
            if memo.contains_key(&current) {
                continue;
            }
            let (term, origin) = &self.terms[current.id];
            budget = budget.saturating_sub(1 + current.indices.len());
            if budget == 0 || current.indices.len() > 4096 || result.rows.len() >= 1_000_000 {
                return reject(*origin, "scope.limit");
            }
            let children = current.inputs(term);
            if children.iter().any(|k| !memo.contains_key(k)) {
                work.push(current);
                work.extend(children);
                continue;
            }
            let inputs: Vec<Id> = children.iter().map(|k| memo[k]).collect();
            let id = if matches!(term.form, Form::Abbreviation(_)) {
                inputs[0]
            } else {
                let form = if let Form::Variable(i) = term.form {
                    Form::Variable(current.rename(i))
                } else {
                    term.form.clone()
                };
                let filled = Term { form, inputs };
                *result.ids.entry(filled).or_insert_with_key(|node| {
                    let id = result.rows.len();
                    result.rows.push(node.row());
                    result.origins.push(syntax[*origin].span);
                    id
                })
            };
            memo.insert(current, id);
        }
        Ok(keys.into_iter().map(|k| memo[&k]).collect())
    }
}
