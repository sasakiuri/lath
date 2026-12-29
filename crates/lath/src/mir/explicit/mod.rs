//! Fully applied library declarations. This is an untrusted compiler for
//! the project-specific kernel checks. It cannot load any project itself.

mod expression;
mod terms;

use super::{excessive_depth, Graph};
use crate::{parser, settings::sha256, Error};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};
use terms::Resolved;

const BACKEND: &str = include_str!("../../../../../backends/lean/formal/Arguments.lean.in");
const PAYLOAD: &str = "__LATH_ARGUMENTS__";
const LIMIT: usize = 8 * 1024 * 1024;

#[derive(Debug)]
struct Failure {
    node: usize,
    code: &'static str,
}
type Result<T> = std::result::Result<T, Failure>;

fn reject<T>(node: usize, code: &'static str) -> Result<T> {
    Err(Failure { node, code })
}

fn valid_component(s: &str) -> bool {
    let mut chars = s.chars();
    chars.next().is_some_and(|c| c.is_alphabetic() || c == '_')
        && chars.all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
        && !matches!(s, "sorry" | "sorryAx" | "admit" | "unsafeCast")
}

fn valid_external(name: &str) -> bool {
    name.len() <= 1024
        && name
            .split('.')
            .all(|s| valid_component(s) || s.parse::<u64>().is_ok_and(|n| s == n.to_string()))
}

fn reserved(s: &str) -> bool {
    matches!(
        s,
        "Sort" | "Type" | "Prop" | "project" | "implicit" | "instance" | "strict"
    )
}

fn published(g: &Graph, n: usize) -> Result<String> {
    let text = g.text(g.children(n)[1]);
    match serde_json::from_str::<String>(text) {
        Ok(value) if valid_external(&value) => Ok(value),
        _ => reject(n, "module.reference"),
    }
}

fn number(g: &Graph, n: usize) -> Result<u32> {
    let text = g.text(n);
    match text.parse::<u32>() {
        Ok(value) if text == value.to_string() => Ok(value),
        _ => reject(n, "expression.number"),
    }
}

fn level_names(g: &Graph, title: usize) -> Result<Vec<String>> {
    let mut parameters = Vec::<String>::new();
    if let Some(levels) = g.one(title, "levelNames") {
        for id in expression::names(g, levels) {
            let level = g.text(id);
            if parameters.iter().any(|p| p == level) {
                return reject(id, "scope.duplicate");
            }
            parameters.push(level.to_owned());
        }
    }
    Ok(parameters)
}

#[derive(Default)]
struct Symbol {
    external: String,
    arity: Option<usize>,
}

#[derive(Default)]
struct Program {
    symbols: HashMap<String, Symbol>,
    paths: HashSet<String>,
    levels: Vec<Value>,
    level_ids: HashMap<Value, usize>,
    terms: Resolved,
    declarations: Vec<Value>,
    families: Vec<Value>,
    origins: Vec<[usize; 2]>,
    names: Vec<String>,
}

#[derive(Default)]
struct Attributes {
    hint: Value,
    reduction: Option<String>,
    protected: bool,
    simplify: bool,
    instance: Option<u32>,
}

impl Attributes {
    fn read(g: &Graph, title: usize, kind: &str) -> Result<Self> {
        let mut attrs = Self::default();
        for n in g.all(title, "declarationAttribute") {
            let c = g.children(n);
            let keyword = g.text(c[0]);
            match keyword {
                "protected" if !attrs.protected => attrs.protected = true,
                "simplify" if !attrs.simplify && kind == "theorem" => attrs.simplify = true,
                "instance" if attrs.instance.is_none() => attrs.instance = Some(number(g, c[1])?),
                "reduction" if attrs.reduction.is_none() && kind == "define" => {
                    attrs.reduction = Some(g.words(c[1]))
                }
                "opaque" | "unfolding" | "abbreviation"
                    if kind == "define" && attrs.hint.is_null() =>
                {
                    attrs.hint = if keyword == "unfolding" {
                        json!(number(g, c[1])?)
                    } else {
                        json!(keyword)
                    }
                }
                _ => return reject(n, "declaration.attribute"),
            }
        }
        Ok(attrs)
    }
}

impl Program {
    fn register(
        &mut self,
        g: &Graph,
        id: usize,
        external: String,
        arity: Option<usize>,
    ) -> Result<()> {
        let name = g.text(id);
        if reserved(name) || self.symbols.contains_key(name) {
            return reject(id, "scope.duplicate");
        }
        if !valid_external(&external) || !self.paths.insert(external.clone()) {
            return reject(id, "module.reference");
        }
        self.symbols
            .insert(name.to_owned(), Symbol { external, arity });
        Ok(())
    }

    fn header(&mut self, g: &Graph, n: usize) -> Result<(String, Vec<String>)> {
        let module = g.words(g.children(g.one(n, "module").unwrap())[1]);
        let mut imports = vec![];
        for row in g.all(n, "libraryImport") {
            let name = g.words(g.children(row)[1]);
            if name == module || imports.contains(&name) {
                return reject(row, "module.import");
            }
            imports.push(name);
        }
        for row in g.all(n, "libraryUse") {
            let c = g.children(row);
            let path = g.children(c[1])[0];
            let external = if g.kind(path) == "TEXT" {
                serde_json::from_str(g.text(path)).map_err(|_| Failure {
                    node: path,
                    code: "module.reference",
                })?
            } else {
                g.words(path)
            };
            self.register(g, c[3], external, None)?;
        }
        Ok((module, imports))
    }

    fn family(&mut self, g: &Graph, n: usize) -> Result<()> {
        let c = g.children(n);
        let name = c[1];
        let path = published(g, c[2])?;
        let parameters = level_names(g, n)?;
        let count_node = g.one(n, "NUM").unwrap();
        let count = number(g, count_node)?;
        if count > 256 {
            return reject(count_node, "scope.limit");
        }
        let ctor = g.children(g.one(n, "familyConstructor").unwrap())[1];
        let eliminator = g.children(g.one(n, "familyEliminator").unwrap())[1];
        let roots = expression::resolve(self, g, n, &parameters, Some((name, &path)))?;
        let constructor = format!("{path}.mk");
        let recursor = format!("{path}.rec");
        self.register(g, ctor, constructor.clone(), Some(parameters.len()))?;
        self.register(g, eliminator, recursor.clone(), Some(parameters.len() + 1))?;
        self.families.push(json!({
            "declaration":self.declarations.len(),
            "names":[path,constructor,recursor],
            "origins":[g.tree[name].span,g.tree[ctor].span,g.tree[eliminator].span]
        }));
        self.declarations.push(json!([
            "family", path, parameters, roots[0], roots[1], count, "default", false, false, null
        ]));
        self.origins.push(g.tree[n].span);
        self.names.extend([path, constructor, recursor]);
        Ok(())
    }

    fn declaration(&mut self, g: &Graph, n: usize) -> Result<()> {
        if g.kind(n) == "explicitFamily" {
            return self.family(g, n);
        }
        let c = g.children(n);
        let kind = g.text(c[0]);
        let title = c[1];
        let name = g.children(title)[0];
        let external = published(g, g.children(title)[1])?;
        if self.paths.contains(&external) {
            return reject(name, "module.reference");
        }
        let attrs = Attributes::read(g, title, kind)?;
        let parameters = level_names(g, title)?;
        let roots = expression::resolve(self, g, n, &parameters, None)?;
        self.register(g, name, external.clone(), Some(parameters.len()))?;
        self.declarations.push(json!([
            kind,
            external,
            parameters,
            roots[0],
            roots[1],
            attrs.hint,
            attrs.reduction.as_deref().unwrap_or("default"),
            attrs.protected,
            attrs.simplify,
            attrs.instance
        ]));
        self.origins.push(g.tree[n].span);
        self.names.push(external);
        Ok(())
    }

    fn emit(mut self, graph: &Graph, n: usize) -> Result<Value> {
        let head = graph.one(n, "explicitHeader").unwrap_or(n);
        let (module, imports) = self.header(graph, head)?;
        for row in graph.all(n, "explicitDeclaration") {
            self.declaration(graph, graph.children(row)[0])?;
        }
        let mut code = String::new();
        for name in &imports {
            code.push_str(&format!("import «{}»\n", name.replace('.', "».«")));
        }
        // An explicit imports-only unit must add no Lean commands at all.
        if !self.declarations.is_empty() {
            let data = (&self.levels, &self.terms.rows, &self.declarations);
            let text =
                serde_json::to_string(&data).expect("only values from the closed term grammar");
            let payload = serde_json::to_string(&text).expect("a string literal");
            code.push_str(&BACKEND.replace(PAYLOAD, &payload));
        }
        let mut mir = json!({"format":"lath.mir.explicitArguments","version":1,"grammar":1,
            "unit":module,"revision":sha256(graph.source.as_bytes()),"verified":false,
            "header":graph.tree[head].span,"declarationOrigins":self.origins,
            "termOrigins":self.terms.origins});
        if self.declarations.is_empty() {
            mir["version"] = json!(3);
            mir["extensions"] = json!({"explicitImports":1});
        } else if !self.families.is_empty() {
            mir["version"] = json!(2);
            let polymorphic = self.declarations.iter().any(|row| {
                row[0] == "family" && row[2].as_array().is_some_and(|us| !us.is_empty())
            });
            mir["extensions"] = json!({"explicitFamilies":if polymorphic {2} else {1}});
            mir["families"] = Value::Array(self.families);
        }
        if self.terms.rows.iter().any(|row| row[0] == "string") {
            mir["version"] = json!(4);
            mir["extensions"]["explicitStrings"] = json!(1);
        }
        mir["levels"] = Value::Array(self.levels);
        mir["expressions"] = Value::Array(self.terms.rows);
        mir["declarations"] = Value::Array(self.declarations);
        let mut result = json!({"complete":true,"verified":false,"state":"pending","diagnostics":[],
            "emission":{"module":module,"imports":imports,"names":self.names,"code":code}});
        result["mir"] = mir;
        Ok(result)
    }
}

fn failure(diagnostics: Value) -> Value {
    json!({"complete":false,"state":"rejected","verified":false,"diagnostics":diagnostics,
        "mir":null,"emission":null})
}

/// Emit only an inert candidate. A complete result cannot confer verification.
pub fn compile(source: &str) -> std::result::Result<Value, Error> {
    if source.len() > LIMIT {
        return Ok(failure(
            json!([{"code":"scope.limit","span":[0,source.len()]}]),
        ));
    }
    let tree = parser::parse(source, "explicitModule")?;
    if !tree.complete {
        return Ok(failure(json!(tree.diagnostics)));
    }
    if let Some(span) = excessive_depth(&tree.syntax) {
        return Ok(failure(json!([{"code":"scope.limit","span":span}])));
    }
    let graph = Graph::new(source, &tree.syntax);
    let root = tree.syntax.len() - 1;
    match Program::default().emit(&graph, root) {
        Ok(result) => Ok(result),
        Err(e) => Ok(failure(
            json!([{"code":e.code, "span":graph.tree[e.node].span}]),
        )),
    }
}
