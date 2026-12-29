//! Resolve a single declaration against earlier declarations and imports.

use super::terms::{Form, Local};
use super::{
    number, published, reject, reserved, valid_component, Failure, Graph, Program, Result,
};
use serde_json::{json, Value};
use std::collections::HashMap;

pub(super) fn names(g: &Graph, n: usize) -> Vec<usize> {
    arguments(g, n, "moreName")
}

fn arguments(g: &Graph, n: usize, more: &str) -> Vec<usize> {
    let mut result = vec![g.children(n)[1]];
    for child in g.all(n, more) {
        result.push(g.children(child)[1]);
    }
    result
}

struct Short {
    origin: usize,
    term: usize,
    arity: usize,
    used: bool,
}

struct Context<'a, 's> {
    program: &'a mut Program,
    graph: &'a Graph<'s>,
    levels: &'a [String],
    bound: Vec<String>,
    abbreviations: HashMap<String, Short>,
    terms: Local,
}

impl Context<'_, '_> {
    fn level_id(&mut self, row: Value) -> usize {
        let pool = &mut self.program.levels;
        *self
            .program
            .level_ids
            .entry(row)
            .or_insert_with_key(|level| {
                let id = pool.len();
                pool.push(level.clone());
                id
            })
    }

    fn level(&mut self, n: usize) -> Result<usize> {
        let g = self.graph;
        let c = g.children(n);
        let name = g.text(c[0]);
        let value = if c.len() > 1 {
            let mut row = vec![json!(name)];
            for arg in g.all(n, "universeLevel") {
                row.push(json!(self.level(arg)?));
            }
            Value::Array(row)
        } else if g.kind(c[0]) == "NUM" {
            let x = number(g, c[0])?;
            if x > 1024 {
                return reject(n, "scope.limit");
            }
            json!(x)
        } else if self.levels.iter().any(|p| p == name) {
            json!(name)
        } else {
            return reject(n, "scope.universe");
        };
        Ok(self.level_id(value))
    }

    fn bind(&mut self, id: usize) -> Result<String> {
        let name = self.graph.text(id);
        if self.bound.len() >= 256 {
            return reject(id, "scope.limit");
        }
        if self.bound.iter().any(|x| x == name)
            || reserved(name)
            || self.program.symbols.contains_key(name)
            || self.abbreviations.contains_key(name)
        {
            return reject(id, "scope.duplicate");
        }
        self.bound.push(name.to_owned());
        Ok(name.to_owned())
    }

    fn local(&mut self, n: usize) -> Result<String> {
        let g = self.graph;
        let c = g.children(n);
        let alias = self.bind(c[0])?;
        if c.len() == 1 {
            return Ok(alias);
        }
        let name = published(g, c[1])?;
        if !valid_component(&name) {
            return reject(n, "module.reference");
        }
        Ok(name)
    }

    fn abbreviation(&mut self, n: usize) -> Result<()> {
        let g = self.graph;
        let id = g.children(n)[1];
        let alias = self.bind(id)?;
        self.bound.clear();
        if let Some(args) = g.one(n, "formalArguments") {
            for arg in names(g, args) {
                if g.text(arg) == alias {
                    return reject(arg, "scope.duplicate");
                }
                self.bind(arg)?;
            }
        }
        let arity = self.bound.len();
        let term = self.expression(g.one(n, "explicitExpression").unwrap())?;
        self.bound.clear();
        self.abbreviations.insert(
            alias,
            Short {
                origin: n,
                term,
                arity,
                used: false,
            },
        );
        Ok(())
    }

    fn index(&self, name: &str) -> Option<usize> {
        self.bound.iter().rev().position(|x| x == name)
    }

    fn instantiate(&mut self, n: usize, name: &str, args: &mut &[usize]) -> Result<usize> {
        let g = self.graph;
        let info = self.abbreviations.get_mut(name).unwrap();
        info.used = true;
        let (arity, body) = (info.arity, info.term);
        if arity == 0 {
            return Ok(body);
        }
        let Some((&params, rest)) = args.split_first() else {
            return reject(n, "scope.arity");
        };
        *args = rest;
        let actual = arguments(g, params, "moreExplicit");
        if actual.len() != arity {
            return reject(params, "scope.arity");
        }
        let mut renaming = vec![];
        for arg in actual.into_iter().rev() {
            // A variable consists of an expression, a head, and one name.
            let Some(head) = g.one(arg, "explicitHead") else {
                return reject(arg, "scope.variable");
            };
            let word = g.children(head)[0];
            if g.children(arg).len() != 1 || g.children(head).len() != 1 || g.kind(word) != "NAME" {
                return reject(arg, "scope.variable");
            }
            let Some(i) = self.index(g.text(word)) else {
                return reject(word, "scope.variable");
            };
            if renaming.contains(&i) {
                return reject(word, "scope.duplicate");
            }
            renaming.push(i);
        }
        Ok(self.terms.add(n, Form::Abbreviation(renaming), vec![body]))
    }

    fn head(&mut self, n: usize, args: &mut &[usize]) -> Result<usize> {
        let g = self.graph;
        let c = g.children(n);
        let name = g.text(c[0]);
        if name == "(" {
            return self.expression(c[1]);
        }
        if name == "project" && c.len() == 8 {
            let reference = self
                .program
                .symbols
                .get(g.text(c[2]))
                .ok_or(Failure {
                    node: c[2],
                    code: "scope.unknown",
                })?
                .external
                .clone();
            let index = number(g, c[4])?;
            let value = self.expression(c[6])?;
            return Ok(self
                .terms
                .add(n, Form::Project(reference, index), vec![value]));
        }
        let mut us = vec![];
        if let Some(levels) = g.one(n, "levelArguments") {
            for arg in arguments(g, levels, "moreLevel") {
                us.push(self.level(arg)?);
            }
        }
        let form = if g.kind(c[0]) == "NUM" {
            if name.len() > 4096 || (name.starts_with('0') && name.len() > 1) {
                return reject(n, "expression.number");
            }
            Form::Natural(name.to_owned())
        } else if g.kind(c[0]) == "TEXT" {
            // Text in expression position is literal data, never a name.
            Form::StringLiteral(serde_json::from_str(name).map_err(|_| Failure {
                node: n,
                code: "expression.string",
            })?)
        } else if matches!(name, "Prop" | "Type") && us.is_empty() {
            Form::Sort(self.level_id(json!(u8::from(name == "Type"))))
        } else if name == "Sort" && us.len() == 1 {
            Form::Sort(us[0])
        } else if let Some(i) = self.index(name) {
            if !us.is_empty() {
                return reject(n, "scope.universe");
            }
            Form::Variable(i)
        } else if self.abbreviations.contains_key(name) {
            if !us.is_empty() {
                return reject(n, "scope.universe");
            }
            return self.instantiate(n, name, args);
        } else if let Some(symbol) = self.program.symbols.get(name) {
            if symbol.arity.is_some_and(|count| count != us.len()) {
                return reject(n, "scope.universe");
            }
            Form::Reference(symbol.external.clone(), us)
        } else {
            return reject(n, "scope.unknown");
        };
        Ok(self.terms.add(n, form, vec![]))
    }

    fn expression(&mut self, n: usize) -> Result<usize> {
        let g = self.graph;
        let c = g.children(n);
        if let Some(binder) = g.one(n, "explicitBinder") {
            let op = if g.text(c[0]) == "∀" {
                "forall"
            } else {
                "function"
            };
            let mode = g
                .one(binder, "bindingMode")
                .map_or_else(|| "explicit".to_owned(), |i| g.words(i));
            let ty = self.expression(g.one(binder, "explicitExpression").unwrap())?;
            let name = self.local(g.one(binder, "localName").unwrap())?;
            let body = self.expression(*c.last().unwrap())?;
            self.bound.pop();
            return Ok(self
                .terms
                .add(n, Form::Bind(op, name, mode), vec![ty, body]));
        }
        if let Some(binding) = g.one(n, "localValue") {
            let b = g.children(binding);
            let ty = self.expression(b[3])?;
            let value = self.expression(b[5])?;
            let name = self.local(b[1])?;
            let body = self.expression(c[2])?;
            self.bound.pop();
            return Ok(self.terms.add(
                n,
                Form::Local(name, g.text(b[0]) == "have"),
                vec![ty, value, body],
            ));
        }
        let mut args = &c[1..];
        let mut term = self.head(c[0], &mut args)?;
        for &list in args {
            for arg in arguments(g, list, "moreExplicit") {
                let x = self.expression(arg)?;
                term = self.terms.add(n, Form::Apply, vec![term, x]);
            }
        }
        Ok(term)
    }
}

pub(super) fn resolve(
    program: &mut Program,
    graph: &Graph,
    n: usize,
    levels: &[String],
    family: Option<(usize, &str)>,
) -> Result<Vec<usize>> {
    let mut ctx = Context {
        program,
        graph,
        levels,
        bound: vec![],
        abbreviations: HashMap::new(),
        terms: Local::default(),
    };
    let mut roots = vec![];
    for &c in graph.children(n) {
        match graph.kind(c) {
            "explicitExpression" => roots.push(ctx.expression(c)?),
            "abbreviation" => ctx.abbreviation(c)?,
            "familyConstructor" => {
                // The family may occur in the constructor signature, never
                // in its own sort. Constructor and eliminator enter later.
                let (id, path) = family.ok_or(Failure {
                    node: c,
                    code: "module.reference",
                })?;
                if ctx.abbreviations.contains_key(graph.text(id)) {
                    return reject(id, "scope.duplicate");
                }
                ctx.program
                    .register(graph, id, path.to_owned(), Some(levels.len()))?;
            }
            _ => {}
        }
    }
    if let Some(id) = ctx
        .abbreviations
        .values()
        .filter(|a| !a.used)
        .map(|a| a.origin)
        .min()
    {
        return reject(id, "scope.unused");
    }
    ctx.terms
        .resolve(&roots, graph.tree, &mut ctx.program.terms)
}
