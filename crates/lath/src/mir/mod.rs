//! Typed source lowering over the shared document tree. The immutable source
//! snapshot owns every origin. Successful lowering never certifies a proof.

mod diagnostics;
mod document;
pub mod explicit;
mod expression;
pub mod library;
mod logic;
mod obligations;
pub mod premises;
mod proof;
pub(crate) mod rational;
pub(crate) mod replacement;
pub(crate) mod scalar;

use crate::{parser, source::Kind, Error};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};

pub(crate) use diagnostics::is_library;
pub(crate) use expression::{scalar as scalar_domain, signature};
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) use logic::reason_types;
pub(crate) use logic::{alpha, reflexive};

#[cfg(target_os = "linux")]
pub(crate) fn reduce(mir: &Value, term: &Value) -> Result<Value, &'static str> {
    logic::Logic::new(mir).reduce(term)
}

type Binding = (String, Option<String>);

/// Visible order matters for captured proof contexts and premise inventories.
#[derive(Clone, Default)]
struct Scope {
    names: Vec<String>,
    bindings: HashMap<String, Binding>,
}

impl Scope {
    fn get(&self, name: &str) -> Option<&Binding> {
        self.bindings.get(name)
    }

    fn insert(&mut self, name: String, value: Binding) {
        if self.bindings.insert(name.clone(), value).is_none() {
            self.names.push(name);
        }
    }

    fn remove(&mut self, name: &str) {
        self.names.retain(|n| n != name);
        self.bindings.remove(name);
    }

    fn values(&self) -> impl Iterator<Item = &Binding> {
        self.names.iter().map(|name| &self.bindings[name])
    }
}

pub(crate) fn extensions(rows: &[Value]) -> Option<Value> {
    let mut tags = json!({});
    if rows.iter().any(scalar_extension) {
        tags["realScalars"] = json!(1);
    }
    if rows.iter().any(|row| {
        row["type"].as_str().is_some_and(|ty| ty.contains('ℤ'))
            || row["op"] == "↑ℤ"
            || (row["op"] == "-" && row["type"] == "ℕ")
    }) {
        tags["integerScalars"] = json!(1);
    }
    if rows.iter().any(|row| {
        row["type"].as_str().is_some_and(|ty| ty.contains('ℚ'))
            || matches!(row["op"].as_str(), Some("↑ℚ" | "≠"))
            || (row["form"] == "scalar"
                && rational::reason(row["value"].as_str().unwrap_or_default()))
    }) {
        tags["rationalScalars"] = json!(1);
    }
    if rows.iter().any(|row| row["form"] == "replacement") {
        tags["directedEquality"] = json!(1);
    }
    (tags != json!({})).then_some(tags)
}

fn scalar_extension(row: &Value) -> bool {
    row["implicit"] == true
        || matches!(row["op"].as_str(), Some("abs" | "max"))
        || (matches!(row["op"].as_str(), Some("-" | "/")) && row["type"] == "ℝ")
        || (row["form"] == "scalar" && !rational::reason(row["value"].as_str().unwrap_or_default()))
        || (row["kind"] == "declaration" && row["name"].as_str().is_some_and(|n| n.contains('.')))
}

struct Graph<'a> {
    source: &'a str,
    tree: &'a [parser::Syntax],
    origins: Vec<String>,
    nodes: Vec<Value>,
    index: HashMap<String, usize>,
    edges: Vec<Value>,
    closed_claims: HashMap<String, String>,
    fact_shapes: HashMap<String, String>,
    argument_errors: Vec<Value>,
    library_types: HashMap<String, library::Domain>,
    anchors: HashMap<String, Vec<String>>,
    links: Vec<(String, String)>,
}

impl<'s> Graph<'s> {
    fn new(source: &'s str, tree: &'s [parser::Syntax]) -> Self {
        Self {
            source,
            tree,
            origins: vec![String::new(); tree.len()],
            nodes: Vec::new(),
            index: HashMap::new(),
            edges: Vec::new(),
            closed_claims: HashMap::new(),
            fact_shapes: HashMap::new(),
            argument_errors: Vec::new(),
            library_types: HashMap::new(),
            anchors: HashMap::new(),
            links: Vec::new(),
        }
    }

    fn kind(&self, node: usize) -> &'static str {
        self.tree[node].kind
    }
    fn children(&self, node: usize) -> &[usize] {
        &self.tree[node].children
    }
    fn text(&self, node: usize) -> &str {
        let [start, end] = self.tree[node].span;
        if self.children(node).is_empty() {
            &self.source[start..end]
        } else {
            ""
        }
    }
    fn words(&self, node: usize) -> String {
        if self.children(node).is_empty() {
            return self.text(node).to_owned();
        }
        let separator = if matches!(self.kind(node), "reference" | "qualified" | "component") {
            ""
        } else {
            " "
        };
        self.children(node)
            .iter()
            .copied()
            .filter(|&i| self.kind(i) != "NL")
            .map(|i| self.words(i))
            .collect::<Vec<_>>()
            .join(separator)
    }
    fn one(&self, node: usize, kind: &str) -> Option<usize> {
        self.children(node)
            .iter()
            .copied()
            .find(|&child| self.kind(child) == kind)
    }
    fn all(&self, node: usize, kind: &str) -> Vec<usize> {
        self.children(node)
            .iter()
            .copied()
            .filter(|&child| self.kind(child) == kind)
            .collect()
    }
    fn origin(&self, node: usize) -> &str {
        &self.origins[node]
    }

    fn row(&self, key: &str) -> &Value {
        self.index
            .get(key)
            .map_or(&Value::Null, |&i| &self.nodes[i])
    }
    fn row_mut(&mut self, key: &str) -> &mut Value {
        &mut self.nodes[self.index[key]]
    }
    fn edge(&mut self, from: &str, role: &str, to: &str) {
        self.edges.push(json!({"from":from,"role":role,"to":to}));
    }
    fn push(&mut self, key: &str, row: Value) {
        self.index.insert(key.to_owned(), self.nodes.len());
        self.nodes.push(row);
    }
    fn add(&mut self, row: Value) -> String {
        let key = row["id"].as_str().unwrap().to_owned();
        self.edge(&key, "origin", row["origin"].as_str().unwrap());
        self.push(&key, row);
        key
    }
    fn record(&mut self, node: usize, kind: &str, mut fields: Value) -> String {
        let origin = self.origin(node);
        fields["id"] = json!(format!("{kind}:{origin}"));
        fields["origin"] = json!(origin);
        fields["kind"] = json!(kind);
        self.add(fields)
    }
    fn structure(&mut self, key: &str, signature: &[String]) {
        let id = format!("signature:{}", signature.join("/"));
        if !self.index.contains_key(&id) {
            self.push(
                &id,
                json!({"kind":"structure","id":id,"signature":signature}),
            );
        }
        self.edge(key, "structure", &id);
    }

    fn bind(
        &mut self,
        owner: &str,
        scope: &mut Scope,
        token: usize,
        role: &str,
        typ: Option<&str>,
        proposition: Option<&str>,
    ) -> String {
        let name = self.text(token).to_owned();
        let status = match (scope.get(&name), typ) {
            (Some(_), _) => "invalid",
            (_, None) => "unknown",
            _ => "resolved",
        };
        let key = self.record(
            token,
            "binder",
            json!({"name":name,"role":role,"type":typ,"status":status}),
        );
        self.edge(owner, "binds", &key);
        if let Some(prop) = proposition {
            self.edge(&key, "proposition", prop);
            self.row_mut(&key)["proposition"] = json!(prop);
        }
        let binding = typ.filter(|_| status == "resolved").map(str::to_owned);
        scope.insert(name, (key.clone(), binding));
        key
    }
    fn reference(&mut self, owner: &str, node: usize, scope: &Scope) {
        let name = self.words(node);
        let target = scope.get(&name);
        let status = if target.is_some() { "bound" } else { "unknown" };
        let key = self.record(node, "use", json!({"name":name,"status":status}));
        self.edge(owner, "uses", &key);
        if let Some((id, _)) = target {
            self.edge(&key, "refers", id);
        }
    }
    // Numerals in an explicit application can use an already known scalar
    // domain. An unconstrained numeral must stay ambiguous.
    fn argument_domain(&self, app: usize, scope: &Scope, position: usize) -> Option<String> {
        let parts = self.children(app);
        let head = self.words(parts[0]);
        let domain = |ty: &Value| ty.as_str().filter(|t| *t != "Proof").map(str::to_owned);
        let Some((id, _)) = scope.get(&head) else {
            if matches!(head.as_str(), "add_comm" | "mul_comm") && parts.len() == 3 {
                let [arg] = self.children(parts[3 - position]) else {
                    return None;
                };
                if self.kind(*arg) == "reference" {
                    return scope
                        .get(&self.words(*arg))?
                        .1
                        .clone()
                        .filter(|t| scalar_domain(t));
                }
            }
            return None;
        };
        if !self.index.contains_key(id) {
            return None;
        }
        if position == 1 {
            if let Some((input, _)) = self.row(id)["type"].as_str()?.split_once(" → ") {
                return Some(input.to_owned());
            }
        }
        let mut slot = 1;
        let mut prop = self.row(id)["proposition"]
            .as_str()
            .or_else(|| self.fact_shapes.get(id).map(String::as_str));
        if self.row(id)["kind"] == "declaration" {
            for edge in self.edges.iter().filter(|e| e["from"] == *id) {
                if edge["role"] == "binds" {
                    if self.row(edge["to"].as_str()?)["implicit"] == true {
                        continue;
                    }
                    if slot == position {
                        return domain(&self.row(edge["to"].as_str()?)["type"]);
                    }
                    slot += 1;
                } else if edge["role"] == "conclusion" {
                    prop = edge["to"].as_str();
                }
            }
        }
        while slot <= position {
            let row = self.row(prop?);
            match row["op"].as_str()? {
                "∀" => {
                    if slot == position {
                        return domain(&self.row(row["binder"].as_str()?)["type"]);
                    }
                    prop = row["args"][0].as_str();
                }
                "→" => prop = row["args"][1].as_str(),
                _ => return None,
            }
            slot += 1;
        }
        None
    }
    fn contents(&mut self, node: usize, scope: &mut Scope, owner: Option<&str>) {
        for (position, child) in self.children(node).to_vec().into_iter().enumerate() {
            match (self.kind(child), owner) {
                ("reference", Some(key)) => self.reference(key, child, scope),
                ("argument", Some(key)) if self.kind(node) == "application" => {
                    let domain = self.argument_domain(node, scope, position);
                    match self.children(child) {
                        [n] if self.kind(*n) == "NUM" => {
                            let expr = self.expr(*n, scope, domain.as_deref());
                            self.edge(key, "expression", &expr);
                        }
                        [_, t, _] if self.kind(*t) == "term" => {
                            let expr = self.expr(*t, scope, domain.as_deref());
                            self.edge(key, "expression", &expr);
                        }
                        _ => {
                            // Lean can insert coercions when applying a local
                            // theorem. Retain the declared domain even when
                            // the resulting proposition would be unchanged.
                            if let Some(expected) = domain {
                                let actual = match self.children(child) {
                                    [n] if self.kind(*n) == "reference" => {
                                        scope.get(&self.words(*n)).and_then(|v| v.1.clone())
                                    }
                                    [_, a, _] if self.kind(*a) == "application" => {
                                        let parts = self.children(*a);
                                        let binding = scope
                                            .get(&self.words(parts[0]))
                                            .and_then(|v| v.1.as_deref());
                                        match (parts.len(), binding) {
                                            (1, ty) => ty.map(str::to_owned),
                                            (2, Some(ty)) => {
                                                ty.split_once(" → ").map(|(_, t)| t.to_owned())
                                            }
                                            _ => None,
                                        }
                                    }
                                    _ => None,
                                };
                                if let Some(found) = actual.filter(|t| t != &expected) {
                                    self.argument_errors.push(json!({"origin":self.origin(child),"code":"type.mismatch","expected":expected,"actual":found}));
                                }
                            }
                            self.contents(child, scope, Some(key))
                        }
                    }
                }
                (kind, Some(key)) if expression::is_expression(kind) => {
                    let expr = self.expr(child, scope, None);
                    self.edge(key, "expression", &expr);
                }
                ("reason", Some(key)) => self.reason(child, scope, key),
                ("occurrence", _) => (), // A selector, never an arithmetic operand.
                _ => self.contents(child, scope, owner),
            }
        }
    }
}

fn excessive_depth(tree: &[parser::Syntax]) -> Option<[usize; 2]> {
    let mut depths = Vec::with_capacity(tree.len());
    for node in tree {
        let depth = 1 + node
            .children
            .iter()
            .map(|&i| depths[i])
            .max()
            .unwrap_or(0usize);
        if depth > 128 {
            return Some(node.span);
        }
        depths.push(depth);
    }
    None
}

fn token_row(leaf: &parser::Leaf<'_>) -> Value {
    let token = leaf.token;
    let kind = match token.kind {
        Kind::Space => "space",
        Kind::Comment => "comment",
        _ => parser::token_kind(token, leaf.text),
    };
    json!({"kind":kind,"text":leaf.text,"span":[token.start,token.end]})
}

/// Resolve one standalone document in the caller's immutable source unit.
/// Recovery trees are useful in editors, but never supply mathematical input.
pub fn resolve(source: &str, unit: &str) -> Result<Value, Error> {
    resolve_with_imports(source, unit, &BTreeMap::new())
}

/// Only the project linker supplies previously resolved external signatures.
/// A binding never adds a proposition to the available proof context.
pub(crate) fn resolve_with_imports(
    source: &str,
    unit: &str,
    imports: &BTreeMap<String, Binding>,
) -> Result<Value, Error> {
    resolve_with_policy(source, unit, imports, &[])
}

pub(crate) fn resolve_with_policy(
    source: &str,
    unit: &str,
    imports: &BTreeMap<String, Binding>,
    approvals: &[(&str, &str)],
) -> Result<Value, Error> {
    let mut scope = Scope::default();
    let mut external = BTreeMap::new();
    for (spelling, (id, typ)) in imports {
        if !id.starts_with("declaration:external:") || spelling.is_empty() {
            return Err(Error::new(0, "invalid external declaration identity"));
        }
        if external.insert(id, typ).is_some_and(|prior| prior != typ) {
            return Err(Error::new(0, "inconsistent imported signature"));
        }
        scope.insert(spelling.clone(), (id.clone(), typ.clone()));
    }
    if unit.is_empty() {
        return Err(Error::new(0, "empty source identity"));
    }
    let tree = parser::parse(source, "document")?;
    if !tree.complete {
        return Ok(json!({"verified":false,"complete":false,"mir":null,
            "diagnostics":tree.diagnostics,"obligations":[],"declarations":[],"libraryUses":[]}));
    }
    if let Some(span) = excessive_depth(&tree.syntax) {
        return Ok(json!({"verified":false,"complete":false,"mir":null,
            "diagnostics":[{"code":"scope.limit","span":span}],"obligations":[],"declarations":[],"libraryUses":[]}));
    }
    let root = tree.syntax.len() - 1;
    if let Some(first) = tree.syntax[root].children.first() {
        if matches!(tree.syntax[*first].kind, "libraryModule" | "explicitModule") {
            return Ok(json!({"verified":false,"complete":false,"mir":null,
                "diagnostics":[{"code":"module.environment","span":tree.syntax[*first].span}],
                "obligations":[],"declarations":[],"libraryUses":[]}));
        }
    }
    let mut graph = Graph::new(source, &tree.syntax);
    let syntax = graph.locations(root);
    graph.document(root, scope);
    if graph.nodes.len() != graph.index.len() {
        return Err(Error::new(0, "duplicate mathematical identity"));
    }
    let mut mir = json!({"format":"lath.mir","version":2,"edgeVersion":1,"grammar":1,"catalog":1,
        "unit":unit,"revision":crate::settings::sha256(source.as_bytes()),"production":"document",
        "verified":false,"errors":[]});
    mir["tokens"] = Value::Array(tree.tokens.iter().map(token_row).collect());
    if let Some(tags) = extensions(&graph.nodes) {
        mir["extensions"] = tags;
    }
    if !external.is_empty() {
        // A local graph may only refer to its own IDs. The linked view
        // additionally resolves references into other source units.
        mir["format"] = json!("lath.mir.linked");
        mir["external"] = json!(external);
    }
    mir["syntax"] = Value::Array(syntax);
    mir["nodes"] = Value::Array(graph.nodes);
    mir["edges"] = Value::Array(graph.edges);
    let approved = premises::approved_ids(&mir, approvals);
    let mut diagnostics = graph.argument_errors;
    let mut obligations = obligations::collect(&mir, &mut diagnostics, &approved);
    logic::check(&mir, &mut obligations, &mut diagnostics);
    let (declarations, library) = diagnostics::check(&mir, &mut diagnostics, &approved);
    obligations::exclude_unavailable(&mut obligations, &declarations);
    let mut report = json!({"verified":false,"complete":diagnostics.is_empty()});
    report["mir"] = mir;
    report["libraryUses"] = Value::Array(library);
    report["declarations"] = Value::Array(declarations);
    report["obligations"] = Value::Array(obligations);
    report["diagnostics"] = Value::Array(diagnostics);
    Ok(report)
}
