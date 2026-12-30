//! Lower dependent arguments and proof steps over a provisioned library.
//!
//! This produces inert, unverified candidates. Only an external project with
//! an approved import list and a separate statement can check the result.

mod algebra;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod citation;
mod dimensions;
mod finite;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod lookup;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub use lookup::{cite, search};
mod parameters;
mod read;
pub use read::recover;

use super::{excessive_depth, token_row, Graph, Scope};
use crate::{parser, settings::sha256, Error};
use serde_json::{json, Value};
use std::collections::BTreeSet;

struct Compiler<'s> {
    graph: Graph<'s>,
    module: String,
    namespace: String,
    imports: Vec<String>,
    targets: Vec<String>,
    has_definitions: bool,
    finite_sums: bool,
    lookup: bool,
    pointwise: Vec<Value>,
    code: String,
    mapping: Vec<Value>,
}

// Syntax indices are local to this lowering run. They are never serialized.
pub(super) enum Domain {
    Natural,
    Index(usize),
    Family(Vec<usize>),
    Function(dimensions::Signature),
}

#[derive(Debug)]
struct Mismatch {
    expected: usize,
    actual: usize,
    axis: Option<usize>,
}

#[derive(Debug)]
struct Failure {
    node: usize,
    code: &'static str,
    dimensions: Option<Mismatch>,
}

type Result<T> = std::result::Result<T, Failure>;

fn reject<T>(node: usize, code: &'static str) -> Result<T> {
    Err(Failure {
        node,
        code,
        dimensions: None,
    })
}

fn quote(name: &str) -> String {
    format!("«{}»", name.replace('.', "».«"))
}

fn qualified(namespace: &str, name: &str) -> String {
    if namespace.is_empty() {
        name.to_owned()
    } else {
        format!("{namespace}.{name}")
    }
}

// A quoted external name may contain mathematical letters. Nothing in
// it is interpreted as Lean syntax, an escape or an antiquotation.
fn valid_external(name: &str) -> bool {
    name.split('.').all(|part| {
        let mut chars = part.chars();
        chars.next().is_some_and(char::is_alphabetic)
            && chars.all(|ch| ch.is_alphanumeric() || matches!(ch, '_' | '\''))
            && !matches!(part, "sorryAx" | "sorry" | "admit")
    })
}

fn text(g: &Graph, n: usize) -> String {
    g.text(n).to_owned()
}

fn bind(g: &mut Graph, scope: &mut Scope, owner: &str, n: usize, role: &str) -> Result<String> {
    let name = text(g, n);
    if scope.get(&name).is_some() || matches!(name.as_str(), "Type" | "Prop") {
        return reject(n, "scope.duplicate");
    }
    let key = g.bind(owner, scope, n, role, None, None);
    g.row_mut(&key)["status"] = json!("pending");
    Ok(quote(&name))
}

fn published(g: &Graph, claim: usize) -> Result<String> {
    let Some(node) = g.one(claim, "publishedName") else {
        return Ok(text(g, g.children(claim)[1]));
    };
    let leaf = g.children(node)[1];
    let actual = serde_json::from_str::<String>(g.text(leaf)).unwrap_or_default();
    if !valid_external(&actual)
        || actual.contains('.')
        || matches!(actual.as_str(), "Type" | "Prop")
    {
        return reject(leaf, "module.name");
    }
    Ok(actual)
}

fn reference(g: &mut Graph, scope: &Scope, owner: &str, n: usize) -> Result<String> {
    let name = text(g, n);
    let Some((key, _)) = scope.get(&name) else {
        return reject(n, "scope.unknown");
    };
    g.reference(owner, n, scope);
    let row = g.row(key);
    Ok(match row["external"].as_str() {
        Some(full) => format!("_root_.{}", quote(full)),
        None if row.get("published").is_some() => {
            format!("_root_.{}", quote(row["name"].as_str().unwrap()))
        }
        None => quote(&name),
    })
}

fn factor(
    g: &mut Graph,
    scope: &Scope,
    owner: &str,
    base: usize,
    square: Option<usize>,
) -> Result<String> {
    let Some(suffix) = square else {
        return expression(g, scope, owner, base);
    };
    // Keep all adjacent powers on the innermost operand. Otherwise a
    // second suffix can silently change its base to an enclosing sum.
    let powers = g.children(suffix);
    let exponent = g.children(powers[0])[1];
    if g.text(exponent) != "2" {
        return reject(exponent, "square.exponent");
    }
    if let Some(&extra) = powers.get(1) {
        return reject(extra, "square.grouping");
    }
    // A chosen semigroup operation does not supply a power operation.
    if algebra::selected(g, scope).is_some() {
        return reject(suffix, "algebra.grouping");
    }
    let id = g.record(
        suffix,
        "expression",
        json!({
            "form":"square", "base":g.origin(base), "exponent":2, "status":"pending"
        }),
    );
    g.edge(owner, "expression", &id);
    let term = expression(g, scope, &id, base)?;
    Ok(format!("({term} ^ 2)"))
}

fn factors(g: &mut Graph, scope: &Scope, owner: &str, parts: &[usize]) -> Result<String> {
    let square = parts
        .get(1)
        .copied()
        .filter(|&n| g.kind(n) == "librarySquare");
    let tails = &parts[1 + usize::from(square.is_some())..];
    if !tails.is_empty() && tails.iter().any(|&n| g.text(g.children(n)[0]) == "*") {
        if let Some(key) = algebra::selected(g, scope) {
            if square.is_some() || tails.iter().any(|&n| g.children(n).len() > 2) {
                return reject(parts[1], "algebra.grouping");
            }
            return algebra::product(g, scope, owner, parts, &key);
        }
    }
    let mut term = factor(g, scope, owner, parts[0], square)?;
    if tails.is_empty() {
        return Ok(term);
    }
    for &tail in tails {
        let args = g.children(tail);
        let op = g.words(args[0]);
        let right = factor(g, scope, owner, args[1], args.get(2).copied())?;
        term.push_str(&format!(" {op} {right}"));
    }
    Ok(format!("({term})"))
}

fn expression(g: &mut Graph, scope: &Scope, owner: &str, n: usize) -> Result<String> {
    let c = g.children(n).to_vec();
    match g.kind(n) {
        "judgment" => {
            let id = g.record(n, "expression", json!({"status":"pending"}));
            g.edge(owner, "expression", &id);
            if c.len() >= 3 && g.text(c[1]) == "↦" {
                g.row_mut(&id)["form"] = json!("function");
                let mut nested = scope.clone();
                let x = if g.text(c[0]) == "_" {
                    g.row_mut(&id)["anonymous"] = json!(true);
                    "_".to_owned()
                } else {
                    bind(g, &mut nested, &id, c[0], "parameter")?
                };
                let body = expression(g, &nested, &id, *c.last().unwrap())?;
                return Ok(format!("(fun {x} => {body})"));
            }
            if g.kind(c[0]) == "quantifier" {
                let quantifier = g.words(c[0]);
                if g.text(c[2]) == "∈" {
                    // The bound belongs to the outer context. The element is
                    // available only in membership and the predicate.
                    let set = expression(g, scope, &id, c[3])?;
                    let mut nested = scope.clone();
                    let x = bind(g, &mut nested, &id, c[1], "element")?;
                    let element = &nested.get(g.text(c[1])).unwrap().0;
                    let predicate = *c.last().unwrap();
                    let body = expression(g, &nested, &id, predicate)?;
                    let op = if quantifier == "∀" { "→" } else { "∧" };
                    let bound = json!({"quantifier":quantifier, "binder":element, "set":g.origin(c[3]),
                        "connective":op, "predicate":g.origin(predicate)});
                    g.row_mut(&id)["form"] = json!("bounded");
                    g.row_mut(&id)["bounded"] = bound;
                    return Ok(format!("({quantifier} {x}, (({x} ∈ {set}) {op} {body}))"));
                }
                let typ = expression(g, scope, &id, c[3])?;
                let mut nested = scope.clone();
                let x = if g.text(c[1]) == "_" {
                    g.row_mut(&id)["anonymous"] = json!(true);
                    "_".to_owned()
                } else {
                    let name = bind(g, &mut nested, &id, c[1], "quantified")?;
                    let key = &nested.get(g.text(c[1])).unwrap().0;
                    finite::family(g, scope, key, c[3]);
                    name
                };
                let body = expression(g, &nested, &id, *c.last().unwrap())?;
                return Ok(format!("({quantifier} {x} : {typ}, {body})"));
            }
            let first = expression(g, scope, &id, c[0])?;
            if c.len() == 1 {
                return Ok(first);
            }
            let next = *g.children(c[1]).last().unwrap();
            let right = expression(g, scope, &id, next)?;
            if g.kind(c[1]) == "equivalence" {
                let parts = json!({"left":g.origin(c[0]),"right":g.origin(next),
                    "operator":g.origin(g.children(c[1])[0])});
                g.row_mut(&id)["equivalence"] = parts;
                Ok(format!("({first} ↔ {right})"))
            } else {
                Ok(format!("({first} → {right})"))
            }
        }
        "predicate" if g.text(c[0]) == "¬" => {
            let q = expression(g, scope, owner, c[1])?;
            Ok(format!("(¬ {q})"))
        }
        "factors" => factors(g, scope, owner, &c),
        "alternatives" | "conditions" | "predicate" | "quantity" => {
            let mut term = expression(g, scope, owner, c[0])?;
            if c.len() == 1 {
                return Ok(term);
            }
            for &tail in &c[1..] {
                let args = g.children(tail);
                let op = g.words(args[0]);
                let right = expression(g, scope, owner, *args.last().unwrap())?;
                let op = if op == "<=" { "≤" } else { &op };
                term.push_str(&format!(" {op} {right}"));
            }
            Ok(format!("({term})"))
        }
        "operand" => match (g.kind(c[0]), g.text(c[0])) {
            ("finiteSum", _) => finite::sum(g, scope, owner, c[0]),
            ("finiteAccess", _) => finite::access(g, scope, owner, c[0]),
            ("algebraMember", _) => algebra::member(g, scope, owner, c[0]),
            ("NUM", "1") => algebra::identity(g, scope, owner, c[0]),
            ("NUM", _) | ("domain", _) => Ok(g.words(c[0])),
            ("NAME", _) => {
                if g.text(c[0]) == "Prop" {
                    if c.len() != 1 {
                        return reject(n, "scope.universe");
                    }
                    return Ok("Prop".to_string());
                }
                if g.text(c[0]) == "Fin" && scope.get("Fin").is_none() {
                    return finite::domain(g, scope, owner, n);
                }
                let is_type = g.text(c[0]) == "Type";
                let head = if is_type {
                    "Type".to_owned()
                } else {
                    reference(g, scope, owner, c[0])?
                };
                if c.len() == 1 {
                    return Ok(head);
                }
                let args = g.children(c[1]).to_vec();
                if is_type {
                    let name = g.words(args[1]);
                    if args.len() != 3
                        || !scope
                            .get(&name)
                            .is_some_and(|(id, _)| g.row(id)["role"] == "universe")
                    {
                        return reject(n, "scope.universe");
                    }
                }
                dimensions::check(g, scope, c[0], &args)?;
                let mut values = vec![head, expression(g, scope, owner, args[1])?];
                for &extra in &args[2..args.len() - 1] {
                    let arg = *g.children(extra).last().unwrap();
                    values.push(expression(g, scope, owner, arg)?);
                }
                Ok(format!("({})", values.join(" ")))
            }
            (_, "‖") => Ok(format!("‖{}‖", expression(g, scope, owner, c[1])?)),
            (_, "(") => {
                let val = expression(g, scope, owner, c[1])?;
                if c.len() == 3 {
                    return Ok(format!("({val})"));
                }
                let typ = expression(g, scope, owner, g.children(c[2])[1])?;
                Ok(format!("({val} : {typ})"))
            }
            _ => reject(n, "syntax.unsupported"),
        },
        _ => reject(n, "syntax.unsupported"),
    }
}

// Only a direct proof of a written equality has two known sides here.
// Nested branches and earlier proof steps may have changed the goal.
fn membership_sides(g: &Graph, mut goal: usize, proof: usize) -> Option<Value> {
    let [end] = g.children(proof) else {
        return None;
    };
    g.one(*end, "membershipProof")?;
    while let [child] = g.children(goal) {
        goal = *child;
    }
    let [left, tail] = g.children(goal) else {
        return None;
    };
    let [op, right] = g.children(*tail) else {
        return None;
    };
    (g.kind(*tail) == "comparisonTail" && g.words(*op) == "=")
        .then(|| json!([g.origin(*left), g.origin(*right)]))
}

impl Compiler<'_> {
    fn line(&mut self, n: usize, indent: usize, text: &str) {
        self.fragment(n, &format!("{}{text}\n", "  ".repeat(indent)));
    }

    fn fragment(&mut self, n: usize, text: &str) {
        let start = self.code.len();
        self.code.push_str(text);
        self.mapping.push(json!({"origin":self.graph.origin(n),
            "span":self.graph.tree[n].span,"lean":[start,self.code.len()]}));
    }

    fn step(&mut self, n: usize, scope: &mut Scope, owner: &str, end: usize) -> Result<String> {
        let g = &mut self.graph;
        let c = g.children(n).to_vec();
        let form = text(g, c[0]);
        let id = g.record(n, "step", json!({"form":form,"status":"pending"}));
        g.edge(owner, "step", &id);
        match form.as_str() {
            "pointwise" => {
                let name = bind(g, scope, &id, c[1], "pointwise")?;
                let input = g.text(c[1]);
                let (binder, _) = scope.get(input).unwrap();
                let extent = [g.tree[n].span[1], g.tree[end].span[1]];
                self.pointwise.push(json!({
                    "step":id, "owner":owner, "binder":binder, "input":input,
                    "principle":"funext", "scope":extent
                }));
                Ok(format!("funext {name}"))
            }
            "take" | "assume" => {
                let name = bind(g, scope, &id, c[1], &form)?;
                Ok(format!("intro {name}"))
            }
            "let" if c.len() == 5 => {
                let value = expression(g, scope, &id, c[3])?;
                let name = bind(g, scope, &id, c[1], "localDefinition")?;
                Ok(format!("let {name} := {value}"))
            }
            "use" | "let" => {
                g.row_mut(&id)["form"] = json!("instance");
                g.row_mut(&id)["definition"] = json!(form == "let");
                let value = expression(g, scope, &id, c[2])?;
                // Preserve the kernel distinction between a local definition
                // and a local proof whose value is hidden from the body.
                let binder = if form == "let" { "let" } else { "have" };
                Ok(format!("{binder} := {value}"))
            }
            "have" => {
                let value = expression(g, scope, &id, c[3])?;
                let name = bind(g, scope, &id, c[1], "fact")?;
                Ok(format!("have {name} := {value}"))
            }
            "obtain" => {
                let value = expression(g, scope, &id, c[c.len() - 2])?;
                let mut names = vec![bind(g, scope, &id, c[1], "component")?];
                for &other in &c[2..c.len() - 3] {
                    let token = g.children(other)[1];
                    names.push(bind(g, scope, &id, token, "component")?);
                }
                Ok(format!("obtain ⟨{}⟩ := {value}", names.join(", ")))
            }
            _ => reject(n, "proof.unsupported"),
        }
    }

    fn calculation(&mut self, n: usize, scope: &Scope, id: &str, indent: usize) -> Result<()> {
        let fields = self.graph.children(n).to_vec();
        self.line(fields[0], indent, "calc");
        let mut left = fields[2];
        for (i, link) in self.graph.all(n, "equalityLink").into_iter().enumerate() {
            let g = &mut self.graph;
            let right = g.one(link, "quantity").unwrap();
            let reason = g.one(link, "judgment").unwrap();
            let key = g.record(
                link,
                "equalityLink",
                json!({"number":i+1,"status":"pending"}),
            );
            g.edge(id, "link", &key);
            // Only the first left operand is written. Subsequent links share
            // the preceding right operand's identity, including in the view.
            let lhs = if i == 0 {
                expression(g, scope, &key, left)?
            } else {
                "_".to_owned()
            };
            let rhs = expression(g, scope, &key, right)?;
            let start = g.nodes.len();
            let proof = expression(g, scope, &key, reason)?;
            let laws: Vec<_> = g.nodes[start..]
                .iter()
                .filter(|n| {
                    n["kind"] == "algebraUse" && n["form"] != "operation" && n["form"] != "identity"
                })
                .map(|n| n["id"].clone())
                .collect();
            let range = [
                g.tree[if i == 0 { left } else { link }].span[0],
                g.tree[link].span[1],
            ];
            let entry = json!({"left":g.origin(left),"right":g.origin(right),
                "reason":g.origin(reason),"laws":laws,"span":range});
            g.row_mut(&key)["equality"] = entry;
            self.line(link, indent + 1, &format!("{lhs} = {rhs} := {proof}"));
            left = right;
        }
        Ok(())
    }

    fn membership(
        &mut self,
        n: usize,
        mut scope: Scope,
        owner: &str,
        id: &str,
        indent: usize,
    ) -> Result<()> {
        let [_, _, var, _, f, h, _, left, b, k, _, right] = *self.graph.children(n) else {
            return reject(n, "proof.membership");
        };
        let x = bind(&mut self.graph, &mut scope, id, var, "element")?;
        let element = &scope.get(self.graph.text(var)).unwrap().0;
        self.graph.row_mut(id)["element"] = json!(element);
        self.graph.row_mut(id)["principle"] = json!("Set.ext");
        self.line(
            n,
            indent,
            &format!("apply Set.ext ; intro {x} ; apply Iff.intro"),
        );
        for (index, [label, premise, branch]) in
            [[f, h, left], [b, k, right]].into_iter().enumerate()
        {
            let direction = text(&self.graph, label);
            let mut ctx = scope.clone();
            let key = self.graph.record(
                branch,
                "branch",
                json!({
                    "direction":direction, "element":element, "status":"pending"
                }),
            );
            self.graph.edge(id, "branch", &key);
            let h = bind(&mut self.graph, &mut ctx, &key, premise, "membership")?;
            let hypothesis = &ctx.get(self.graph.text(premise)).unwrap().0;
            self.graph.row_mut(&key)["premise"] = json!(hypothesis);
            if let Some(sides) = self.graph.row(owner).get("membershipSides") {
                let view = json!({"from":sides[index], "to":sides[1-index],
                    "span":[self.graph.tree[label].span[0], self.graph.tree[branch].span[1]]});
                self.graph.row_mut(&key)["inclusion"] = view;
            }
            self.line(premise, indent, &format!("· intro {h}"));
            self.deduction(branch, ctx, &key, indent + 1)?;
        }
        Ok(())
    }

    fn induction(&mut self, n: usize, mut scope: Scope, id: &str, indent: usize) -> Result<()> {
        let g = &mut self.graph;
        let [start, var, _, case, zero, _, base, step, k, h, _, successor] = *g.children(n) else {
            return reject(n, "proof.induction");
        };
        let name = text(g, var);
        let subject = reference(g, &scope, id, var)?;
        let input = &scope.get(&name).unwrap().0;
        if !matches!(
            g.row(input)["role"].as_str(),
            Some("let" | "implicit" | "take" | "predecessor")
        ) {
            return reject(var, "proof.induction");
        }
        let first = g.record(base, "branch", json!({"case":"zero","status":"pending"}));
        let next = g.record(
            successor,
            "branch",
            json!({"case":"successor","status":"pending"}),
        );
        g.edge(id, "branch", &first);
        g.edge(id, "branch", &next);
        // Check freshness before removing the eliminated input. Neither
        // branch may use that input, and only the second gets the hypothesis.
        let mut nested = scope.clone();
        let pred = bind(g, &mut nested, &next, k, "predecessor")?;
        let prior = bind(g, &mut nested, &next, h, "inductionHypothesis")?;
        let data = json!({"principle":"Nat.rec","input":input,"zero":first,"successor":next,
            "predecessor":nested.get(g.text(k)).unwrap().0,
            "hypothesis":nested.get(g.text(h)).unwrap().0,
            "header":[g.tree[start].span[0],g.tree[var].span[1]],
            "baseLabel":[g.tree[case].span[0],g.tree[zero].span[1]],
            "stepLabel":[g.tree[step].span[0],g.tree[h].span[1]]});
        g.row_mut(id)["induction"] = data;
        scope.remove(&name);
        nested.remove(&name);
        self.line(
            var,
            indent,
            &format!("induction {subject} using _root_.Nat.rec"),
        );
        self.line(zero, indent, "case zero =>");
        self.deduction(base, scope, &first, indent + 1)?;
        self.line(step, indent, &format!("case succ {pred} {prior} =>"));
        self.deduction(successor, nested, &next, indent + 1)
    }

    fn deduction(&mut self, n: usize, mut scope: Scope, owner: &str, indent: usize) -> Result<()> {
        let c = self.graph.children(n).to_vec();
        let mut continuing = false;
        for pair in c.windows(2) {
            let step = pair[0];
            let code = self.step(step, &mut scope, owner, *c.last().unwrap())?;
            if let Some(name) = code.strip_prefix("intro ") {
                // Adjacent introductions form one tactic. Keep disjoint
                // generated ranges so each binder still has its own origin.
                let lead = if continuing {
                    String::new()
                } else {
                    format!("{}intro", "  ".repeat(indent))
                };
                let next = self.graph.children(pair[1])[0];
                continuing = matches!(self.graph.text(next), "take" | "assume");
                let eol = if continuing { "" } else { "\n" };
                self.fragment(step, &format!("{lead} {name}{eol}"));
            } else {
                self.line(step, indent, &code);
            }
        }
        let last = *c.last().unwrap();
        let g = &mut self.graph;
        let end = g.children(last).to_vec();
        let head = end[0];
        if let Some(hole) = g.one(last, "HOLE") {
            return reject(hole, "library.hole");
        }
        let form = if end.len() == 1 {
            g.kind(head).to_owned()
        } else if end.len() == 3 {
            "direct".to_owned()
        } else {
            text(g, end[1])
        };
        let id = g.record(last, "step", json!({"form":form,"status":"pending"}));
        g.edge(owner, "step", &id);
        let code = match form.as_str() {
            "direct" => expression(g, &scope, &id, end[1])?,
            "contradiction" => {
                let negation = reference(g, &scope, &id, end[2])?;
                let fact = reference(g, &scope, &id, end[3])?;
                format!("({negation} {fact} : False)")
            }
            "construction" => {
                let mut fields = vec![expression(g, &scope, &id, end[2])?];
                for &field in &end[3..end.len() - 1] {
                    let term = *g.children(field).last().unwrap();
                    fields.push(expression(g, &scope, &id, term)?);
                }
                format!("⟨{}⟩", fields.join(", "))
            }
            "libraryCalculation" => return self.calculation(head, &scope, &id, indent),
            "membershipProof" => return self.membership(head, scope, owner, &id, indent),
            "libraryInduction" => return self.induction(head, scope, &id, indent),
            "separation" | "components" => {
                let branches = g.all(head, "deduction");
                let mut left = scope.clone();
                let line = if form == "separation" {
                    let b = g.children(head).to_vec();
                    let sum = expression(g, &scope, &id, b[1])?;
                    let a = bind(g, &mut left, &id, b[5], "left")?;
                    let z = bind(g, &mut scope, &id, b[10], "right")?;
                    format!("rcases {sum} with {a} | {z}")
                } else {
                    "apply And.intro".to_owned()
                };
                self.line(head, indent, &line);
                for (branch, ctx) in branches.into_iter().zip([left, scope]) {
                    let key = self.graph.record(branch, "branch", json!({}));
                    self.graph.edge(&id, "branch", &key);
                    self.line(branch, indent, "·");
                    self.deduction(branch, ctx, &key, indent + 1)?;
                }
                return Ok(());
            }
            _ => return reject(last, "proof.unsupported"),
        };
        self.line(last, indent, &format!("exact {code}"));
        Ok(())
    }

    fn claim(&mut self, n: usize, outer: &mut Scope) -> Result<()> {
        let g = &mut self.graph;
        let c = g.children(n);
        let definition = g.text(c[0]) == "define";
        let name = text(g, c[1]);
        let exported = published(g, n)?;
        let full = qualified(&self.namespace, &exported);
        if outer.get(&name).is_some() || matches!(name.as_str(), "Type" | "Prop") {
            return reject(n, "scope.duplicate");
        }
        let id = g.record(
            n,
            "declaration",
            json!({"name":full,"form":g.words(c[0]),"status":"pending"}),
        );
        if g.one(n, "publishedName").is_some() {
            g.row_mut(&id)["published"] = json!({"local":name,"component":exported});
        }
        let mut scope = outer.clone();
        let mut parameters = parameters::Parameters::default();
        let goal = g.one(n, "judgment").unwrap();
        let keyword = if !definition {
            "theorem"
        } else if self.finite_sums || parameters::real_result(g, goal) {
            "noncomputable def"
        } else {
            "def"
        };
        let mut line = if self.lookup {
            if definition {
                return reject(n, "library.query");
            }
            format!("def LathQuery.q{}", self.targets.len())
        } else {
            format!("{keyword} {}", quote(&exported))
        };
        for b in g.all(n, "libraryBinder") {
            if let Some(block) = g.one(b, "algebraGroup") {
                line.push_str(&algebra::group(g, &mut scope, &id, block, &parameters)?);
                continue;
            }
            let fields = g.children(b);
            let form = text(g, fields[0]);
            let first = fields[1];
            let body = fields[fields.len() - 2];
            let key = g.record(b, "argument", json!({"form":form}));
            g.edge(&id, "argument", &key);
            let typ = expression(g, &scope, &key, body)?;
            if definition {
                g.row_mut(&key)["domain"] = json!(g.origin(body));
            }
            if form == "instance" {
                line.push_str(&format!(" [{typ}]"));
            } else if g.text(first) == "_" {
                g.row_mut(&key)["anonymous"] = json!(true);
                line.push_str(&format!(" (_ : {typ})"));
            } else {
                let var = bind(g, &mut scope, &key, first, &form)?;
                parameters.bind(g, first, body);
                let bound = scope.get(g.text(first)).unwrap().0.clone();
                finite::family(g, &scope, &bound, body);
                if form == "implicit" {
                    line.push_str(&format!(" {{{var} : {typ}}}"));
                } else {
                    line.push_str(&format!(" ({var} : {typ})"));
                }
            }
        }
        let target = expression(g, &scope, &id, goal)?;
        if definition {
            let body = g.all(n, "judgment")[1];
            let value = expression(g, &scope, &id, body)?;
            parameters.check(g, goal, body)?;
            g.row_mut(&id)["result"] = json!(g.origin(goal));
            g.row_mut(&id)["value"] = json!(g.origin(body));
            if g.all(n, "libraryBinder").is_empty() {
                finite::family(g, &scope, &id, goal);
            } else {
                dimensions::register(g, &scope, &id, n, goal);
            }
            self.has_definitions = true;
            self.fragment(n, &format!("{line} : {target} := "));
            self.fragment(body, &format!("{value}\n"));
        } else {
            let proof = g.one(n, "deduction").unwrap();
            if self.lookup {
                let steps = g.children(proof);
                let Some(hole) = g.one(steps[0], "HOLE").filter(|_| steps.len() == 1) else {
                    return reject(proof, "library.query");
                };
                let pending = g.record(
                    hole,
                    "hole",
                    json!({"status":"pending","span":g.tree[hole].span}),
                );
                g.edge(&id, "hole", &pending);
                g.row_mut(&id)["hole"] = json!(pending);
                g.row_mut(&id)["goal"] = json!(g.origin(goal));
                self.line(n, 0, &format!("{line} : Prop := {target}"));
                self.targets.push(full);
                // No proposition under consideration is a local theorem.
                return Ok(());
            }
            if let Some(sides) = membership_sides(g, goal, proof) {
                g.row_mut(&id)["membershipSides"] = sides;
            }
            self.line(n, 0, &format!("{line} : {target} := by"));
            self.deduction(proof, scope, &id, 1)?;
        }
        self.targets.push(full);
        outer.insert(name, (id, None));
        Ok(())
    }

    fn module(&mut self, n: usize) -> Result<()> {
        let g = &mut self.graph;
        let m = g.one(n, "module").unwrap();
        self.module = g.words(g.children(m)[1]);
        let ns = g.one(n, "libraryNamespace").unwrap();
        self.namespace = g
            .one(ns, "reference")
            .map(|r| g.words(r))
            .unwrap_or_default();
        let owner = g.record(
            m,
            "module",
            json!({"name":self.module,"namespace":self.namespace}),
        );
        let mut targets = BTreeSet::new();
        for claim in g.all(n, "libraryClaim") {
            if !targets.insert(qualified(&self.namespace, &published(g, claim)?)) {
                return reject(claim, "scope.duplicate");
            }
        }
        let mut scope = Scope::default();
        let mut externals = BTreeSet::new();
        for import in g.all(n, "libraryImport") {
            let name = g.words(g.children(import)[1]);
            if self.module == name || self.imports.contains(&name) {
                return reject(import, "module.import");
            }
            let key = g.record(import, "module", json!({"form":"import","name":name}));
            g.edge(&owner, "import", &key);
            self.imports.push(name);
        }
        if !self.lookup {
            for (import, name) in self
                .graph
                .all(n, "libraryImport")
                .into_iter()
                .zip(self.imports.clone())
            {
                self.line(import, 0, &format!("import {}", quote(&name)));
            }
            self.line(ns, 0, "set_option autoImplicit false");
            if self.namespace.is_empty() {
                self.line(ns, 0, "section");
            } else {
                self.line(ns, 0, &format!("namespace {}", quote(&self.namespace)));
            }
            // Both a natural cast and a polymorphic numeral can wrap.
            // The former comes from Mathlib, the latter from Lean itself.
            // Even id(3) can hide the expected index type until elaboration.
            if self.graph.tree.iter().enumerate().any(|(i, node)| {
                matches!(node.kind, "finiteSum" | "finiteAccess")
                    || (node.kind == "NAME" && self.graph.text(i) == "Fin")
            }) {
                if self.imports.iter().any(|module| {
                    matches!(
                        module.as_str(),
                        "Mathlib.Data.Fin.Basic"
                            | "Mathlib.Algebra.BigOperators.Fin"
                            | "Mathlib.Data.Matrix.Mul"
                            | "Mathlib"
                    )
                }) {
                    self.line(ns, 0, "attribute [-instance] _root_.Fin.instNatCast");
                }
                self.line(ns, 0, "attribute [-instance] _root_.Fin.instOfNat");
            }
        }
        for level in self.graph.all(n, "universe") {
            let id = self.graph.children(level)[1];
            let name = bind(&mut self.graph, &mut scope, &owner, id, "universe")?;
            self.line(level, 0, &format!("universe {name}"));
        }
        let g = &mut self.graph;
        for imported in g.all(n, "libraryUse") {
            let c = g.children(imported);
            let original = g.children(c[1])[0];
            let alias = text(g, c[3]);
            let external = if g.kind(original) == "TEXT" {
                serde_json::from_str::<String>(g.text(original)).unwrap_or_default()
            } else {
                g.words(original)
            };
            if self.lookup && external != "Set" {
                let code = if external == "congr_arg_heq" {
                    "library.dependentResult"
                } else {
                    "library.external"
                };
                return reject(original, code);
            }
            if !valid_external(&external)
                || !externals.insert(external.clone())
                || targets.contains(&external)
            {
                return reject(original, "module.reference");
            }
            if scope.get(&alias).is_some() || matches!(alias.as_str(), "Type" | "Prop") {
                return reject(imported, "scope.duplicate");
            }
            let id = g.record(
                imported,
                "library",
                json!({
                    "name":alias,"external":external,"status":"pending"
                }),
            );
            g.edge(&owner, "use", &id);
            scope.insert(alias, (id, None));
        }
        for claim in g.all(n, "libraryClaim") {
            self.claim(claim, &mut scope)?;
        }
        if self.lookup {
            return Ok(());
        }
        if self.namespace.is_empty() {
            self.line(ns, 0, "end");
        } else {
            self.line(ns, 0, &format!("end {}", quote(&self.namespace)));
        }
        Ok(())
    }
}

fn failure(diagnostics: Value) -> Value {
    json!({"complete":false,"verified":false,"state":"rejected",
        "diagnostics":diagnostics,"mir":null,"emission":null})
}

/// Compile from the shared document tree. No files are read, evaluated or written.
/// All imported constants, inferred types and goals still require kernel evidence.
pub fn compile(source: &str) -> std::result::Result<Value, Error> {
    lower(source, false)
}

fn lower(source: &str, lookup: bool) -> std::result::Result<Value, Error> {
    let tree = parser::parse(source, "document")?;
    if !tree.complete {
        return Ok(failure(json!(tree.diagnostics)));
    }
    if let Some(span) = excessive_depth(&tree.syntax) {
        return Ok(failure(json!([{"code":"scope.limit","span":span}])));
    }
    let root = tree.syntax.len() - 1;
    let mut graph = Graph::new(source, &tree.syntax);
    let Some(module) = graph.one(root, "libraryModule") else {
        return Ok(failure(
            json!([{"code":"module.required","span":tree.syntax[root].span}]),
        ));
    };
    let syntax = graph.locations(root);
    let mut compiler = Compiler {
        graph,
        module: String::new(),
        namespace: String::new(),
        imports: vec![],
        targets: vec![],
        has_definitions: false,
        finite_sums: tree.syntax.iter().any(|n| n.kind == "finiteSum"),
        lookup,
        pointwise: Vec::new(),
        mapping: vec![],
        code: String::new(),
    };
    if let Err(Failure {
        node,
        code,
        dimensions,
    }) = compiler.module(module)
    {
        let mut issue = json!({"code":code,"span":tree.syntax[node].span});
        if let Some(Mismatch {
            expected,
            actual,
            axis,
        }) = dimensions
        {
            let expected = compiler.graph.words(expected);
            let actual = compiler.graph.words(actual);
            issue["message"] = json!(if let Some(axis) = axis {
                issue["dimensionAxis"] = json!(axis);
                format!("Axis {axis} expects Fin({expected}), found Fin({actual}).")
            } else if code == "family.dimension" {
                format!("Expected a family on Fin({expected}), found one on Fin({actual}).")
            } else {
                format!("Expected an index in Fin({expected}), found Fin({actual}).")
            });
            issue["expectedDimension"] = json!(expected);
            issue["actualDimension"] = json!(actual);
        }
        return Ok(failure(json!([issue])));
    }
    let graph = compiler.graph;
    if graph.nodes.len() != graph.index.len() {
        return Err(Error::new(0, "duplicate mathematical identity"));
    }
    let mut mir = json!({"format":"lath.mir","version":2,"edgeVersion":1,"grammar":1,"catalog":1,
        "unit":compiler.module,"revision":sha256(source.as_bytes()),"production":"document",
        "extensions":{"libraryProofs":1},"verified":false,"errors":[]});
    if lookup {
        mir["extensions"]["libraryQueries"] = json!(1);
    }
    if compiler.has_definitions {
        mir["extensions"]["libraryDefinitions"] = json!(1);
    }
    if graph.nodes.iter().any(|n| n.get("bounded").is_some()) {
        mir["extensions"]["boundedQuantifiers"] = json!(1);
    }
    if tree.syntax.iter().any(|node| {
        node.kind == "membershipProof"
            || (node.kind == "factorTail" && graph.text(node.children[0]) == "∩")
    }) {
        mir["extensions"]["setMembership"] = json!(1);
    }
    if graph
        .nodes
        .iter()
        .any(|n| n["form"] == "function" && n["anonymous"] == true)
    {
        mir["extensions"]["anonymousFunctions"] = json!(1);
    }
    if graph.nodes.iter().any(|n| n["form"] == "square") {
        mir["extensions"]["librarySquares"] = json!(1);
    }
    if graph.nodes.iter().any(|n| n.get("equivalence").is_some()) {
        mir["extensions"]["libraryEquivalence"] = json!(1);
    }
    if graph.nodes.iter().any(|n| n.get("induction").is_some()) {
        mir["extensions"]["libraryInduction"] = json!(1);
    }
    if graph.nodes.iter().any(|n| n.get("finite").is_some()) {
        mir["extensions"]["finiteFamilies"] = json!(1);
    }
    if graph.nodes.iter().any(|n| n.get("algebra").is_some()) {
        mir["extensions"]["algebra"] = json!(1);
    }
    if graph.nodes.iter().any(|n| n.get("equality").is_some()) {
        mir["extensions"]["libraryCalculations"] = json!(1);
    }
    if !compiler.pointwise.is_empty() {
        mir["extensions"]["pointwise"] = json!(1);
        mir["pointwise"] = Value::Array(compiler.pointwise);
    }
    mir["tokens"] = Value::Array(tree.tokens.iter().map(token_row).collect());
    mir["syntax"] = Value::Array(syntax);
    mir["nodes"] = Value::Array(graph.nodes);
    mir["edges"] = Value::Array(graph.edges);
    let mut report = json!({"complete":true,"verified":false,"state":"pending",
        "diagnostics":[],"emission":{"module":compiler.module,"names":compiler.targets,
            "imports":compiler.imports,"code":compiler.code,"mapping":compiler.mapping}});
    report["mir"] = mir;
    Ok(report)
}
