//! Read-only, project-local name resolution. A successful link records
//! dependencies and selected catalog structures, never proof validity.

use crate::{mir, module_files, parser, settings::sha256, Error};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const EXTERNAL: &str = "declaration:external:";
/// Original source and its resolved graph. Retain only for consumers of the linked syntax.
pub(crate) type Linked = BTreeMap<String, (String, Value)>;
type Closure = BTreeMap<String, BTreeSet<String>>;
type Bindings = BTreeMap<String, (String, Option<String>)>;

fn problem(code: &str, path: &str, name: &str) -> Error {
    Error::new(0, format!("{code}: {path} {name}"))
}

fn field<'a>(row: &'a Value, key: &str) -> &'a str {
    row[key].as_str().expect("shared MIR string field")
}

struct Unit {
    path: String,
    name: String,
    source: String,
    imports: Vec<String>,
    exports: BTreeSet<String>,
}

impl Unit {
    // Read the dependency header from the shared AST before any typed
    // lowering. No declarations from a partial tree can enter the graph.
    fn read(path: String, source: String) -> Result<Self, Error> {
        let tree = parser::parse(&source, "document")?;
        if !tree.complete {
            let offset = tree.diagnostics.first().map_or(0, |d| d.span[0]);
            return Err(Error::new(offset, format!("module.syntax: {path}")));
        }
        let mut name = path.strip_suffix(".lath").unwrap().replace('/', ".");
        let mut seen = BTreeSet::new();
        let mut imports = vec![];
        let mut exports = BTreeSet::new();
        for row in &tree.ast {
            if !matches!(tree.syntax[row.origin].kind, "module" | "dependency") {
                continue;
            }
            let label = tree.ast[row.children[0]].value.as_deref().unwrap();
            match row.kind.as_str() {
                "module" => name = label.to_owned(),
                "import" if !seen.insert(label) => {
                    return Err(problem("module.duplicate_import", &path, label))
                }
                "import" => imports.push(label.to_owned()),
                "export" if !exports.insert(label.to_owned()) => {
                    return Err(problem("module.duplicate_export", &path, label))
                }
                "export" => (),
                _ => unreachable!("shared dependency grammar"),
            }
        }
        Ok(Self {
            path,
            source,
            name,
            imports,
            exports,
        })
    }

    fn error(&self, code: &str, name: &str) -> Error {
        problem(code, &self.path, name)
    }
}

fn schedule(units: &BTreeMap<String, Unit>) -> Result<Vec<String>, Error> {
    let mut waiting = BTreeMap::new();
    let mut users = BTreeMap::<&str, Vec<&str>>::new();
    let mut ready = BTreeSet::new();
    for unit in units.values() {
        let name = unit.name.as_str();
        waiting.insert(name, unit.imports.len());
        if unit.imports.is_empty() {
            ready.insert(name);
        }
        for import in &unit.imports {
            if !units.contains_key(import) {
                return Err(unit.error("module.missing", import));
            }
            users.entry(import).or_default().push(name);
        }
    }
    let mut order = Vec::new();
    while let Some(name) = ready.pop_first() {
        order.push(name.to_owned());
        for &user in users.get(name).into_iter().flatten() {
            let count = waiting.get_mut(user).unwrap();
            *count -= 1;
            if *count == 0 {
                ready.insert(user);
            }
        }
    }
    if let Some((name, _)) = waiting.into_iter().find(|(_, count)| *count > 0) {
        return Err(units[name].error("module.cycle", name));
    }
    Ok(order)
}

#[derive(Default)]
struct Imports {
    bindings: Bindings,
    ambiguous: BTreeSet<String>,
    hidden: BTreeSet<String>,
}

impl Imports {
    fn add(&mut self, declaration: &Value, local_prefix: &str) {
        let id = field(declaration, "id");
        let qualified = id.strip_prefix(local_prefix).unwrap_or(id);
        let name = field(declaration, "name");
        if declaration["exported"] != true {
            self.hidden.insert(qualified.to_owned());
            self.hidden.insert(name.to_owned());
            return;
        }
        let binding = (
            format!("{EXTERNAL}{id}"),
            declaration["type"].as_str().map(str::to_owned),
        );
        self.bindings.insert(qualified.to_owned(), binding.clone());
        // Qualified references stay available even when a short name is
        // ambiguous. A third import must not reintroduce the short binding.
        if self.bindings.remove(name).is_some() {
            self.ambiguous.insert(name.to_owned());
        } else if !self.ambiguous.contains(name) {
            self.bindings.insert(name.to_owned(), binding);
        }
    }

    fn shadows(&self, name: &str) -> bool {
        self.bindings.contains_key(name) || self.ambiguous.contains(name)
    }
}

struct Declaration<'a> {
    row: &'a Value,
    exported: bool,
    statement: Option<&'a str>,
    structures: BTreeSet<Vec<&'a str>>,
    dependencies: BTreeSet<String>,
}

struct Index<'a> {
    nodes: BTreeMap<&'a str, &'a Value>,
    syntax: BTreeMap<&'a str, &'a Value>,
    targets: BTreeMap<&'a str, &'a str>,
    library: BTreeSet<&'a str>,
}

impl<'a> Index<'a> {
    fn new(report: &'a Value) -> Self {
        let graph = &report["mir"];
        let rows = |key: &str| {
            graph[key]
                .as_array()
                .unwrap()
                .iter()
                .map(|n| (field(n, "id"), n))
                .collect()
        };
        let targets = graph["edges"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|e| matches!(field(e, "role"), "refers" | "target"))
            .map(|e| (field(e, "from"), field(e, "to")))
            .collect();
        let library = report["libraryUses"]
            .as_array()
            .unwrap()
            .iter()
            .map(|n| field(n, "id"))
            .collect();
        Self {
            nodes: rows("nodes"),
            syntax: rows("syntax"),
            targets,
            library,
        }
    }

    fn child(&self, row: &Value, kind: &str) -> Option<&'a str> {
        self.syntax[field(row, "origin")]["children"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(Value::as_str)
            .find(|id| self.syntax[*id]["kind"] == kind)
    }

    fn span(&self, id: &str) -> [usize; 2] {
        let span = &self.syntax[id]["span"];
        [
            span[0].as_u64().unwrap() as usize,
            span[1].as_u64().unwrap() as usize,
        ]
    }

    fn target(
        &self,
        unit: &Unit,
        imports: &Imports,
        row: &Value,
        name: &str,
    ) -> Result<Option<String>, Error> {
        let id = field(row, "id");
        if let Some(&target) = self.targets.get(id) {
            if let Some(external) = target.strip_prefix(EXTERNAL) {
                if imports.bindings[name].1.is_none() {
                    return Err(unit.error("proof.conjecture", name));
                }
                return Ok(Some(external.to_owned()));
            }
            let local = self.nodes[target];
            if local["form"] == "conjecture" && row["kind"] != "paper" {
                return Err(unit.error("proof.conjecture", name));
            }
            // Binders and equation labels have no module-level identity.
            return Ok((local["kind"] == "declaration")
                .then(|| format!("{}.{}", unit.name, field(local, "name"))));
        }
        if imports.ambiguous.contains(name) || row["status"] == "ambiguous" {
            return Err(unit.error("module.ambiguous", name));
        }
        if row["kind"] == "paper" {
            if let Some((external, _)) = imports.bindings.get(name) {
                return Ok(Some(external[EXTERNAL.len()..].to_owned()));
            }
        }
        if imports.hidden.contains(name) {
            return Err(unit.error("module.private", name));
        }
        if self.library.contains(id) {
            return Ok(None);
        }
        Err(unit.error("module.unbound", name))
    }
}

fn owner(row: &Value) -> Option<&str> {
    row["origin"]
        .as_str()?
        .split('/')
        .nth(1)?
        .strip_prefix("decl:")
}

impl Unit {
    fn link(
        &self,
        imports: Imports,
        closures: &mut Closure,
        publish: bool,
    ) -> Result<(Value, Value), Error> {
        let report = mir::resolve_with_imports(&self.source, &self.path, &imports.bindings)?;
        if report["mir"].is_null() {
            return Err(self.error("module.limit", &self.name));
        }
        let graph = &report["mir"];
        let index = Index::new(&report);
        let nodes = graph["nodes"].as_array().unwrap();
        let mut declarations = BTreeMap::new();
        let mut order = vec![];
        let mut exports = vec![];
        let mut hidden = BTreeSet::new();
        for row in nodes {
            if row["kind"] == "paper"
                && row["form"] == "equation"
                && imports.shadows(field(row, "value"))
            {
                return Err(self.error("module.capture", field(row, "value")));
            }
            if !matches!(field(row, "kind"), "declaration" | "binder") {
                continue;
            }
            let name = field(row, "name");
            // Check the author's names before any project or paper projection
            // can replace them with fresh transport names, including private
            // predecessors and approved premises.
            if mir::is_library(name)
                || imports.shadows(name)
                || (row["kind"] == "binder" && row["status"] == "invalid")
            {
                return Err(self.error("module.capture", name));
            }
            if row["kind"] != "declaration" {
                continue;
            }
            if declarations.contains_key(name) {
                return Err(self.error("module.duplicate_declaration", name));
            }
            let private = row["visibility"] == "private";
            if private && self.exports.contains(name) {
                return Err(self.error("module.private_export", name));
            }
            let exported =
                publish && !private && (self.exports.is_empty() || self.exports.contains(name));
            let id = format!("{}.{name}", self.name);
            if exported {
                exports.push(id);
            } else {
                hidden.insert(id);
            }
            order.push(name);
            declarations.insert(
                name,
                Declaration {
                    row,
                    exported,
                    statement: index.child(row, "statement"),
                    structures: BTreeSet::new(),
                    dependencies: BTreeSet::new(),
                },
            );
        }
        for name in &self.exports {
            if !declarations.contains_key(name.as_str()) {
                return Err(self.error("module.unknown_export", name));
            }
        }

        for edge in graph["edges"].as_array().unwrap() {
            if edge["role"] != "structure" {
                continue;
            }
            let source = index.nodes[field(edge, "from")];
            if let Some(name) = owner(source) {
                let sig = &index.nodes[field(edge, "to")]["signature"];
                declarations.get_mut(name).unwrap().structures.insert(
                    sig.as_array()
                        .unwrap()
                        .iter()
                        .map(|s| s.as_str().unwrap())
                        .collect(),
                );
            }
        }

        let mut references = Vec::new();
        for row in nodes {
            let (name, origin) = match field(row, "kind") {
                "expression" if row["op"] == "reference" => {
                    (field(row, "value"), field(row, "origin"))
                }
                "use" => (field(row, "name"), field(row, "origin")),
                "paper" if row["form"] == "reference" => {
                    (field(row, "value"), index.child(row, "reference").unwrap())
                }
                _ => continue,
            };
            let Some(target) = index.target(self, &imports, row, name)? else {
                continue;
            };
            let [start, end] = index.span(origin);
            references
                .push(json!({"name":self.source[start..end],"target":target,"span":[start,end]}));
            if let Some(name) = owner(row) {
                let decl = declarations.get_mut(name).unwrap();
                if decl.exported
                    && hidden.contains(&target)
                    && decl
                        .statement
                        .is_some_and(|s| origin.starts_with(&format!("{s}/")))
                {
                    return Err(self.error("module.signature_leak", &target));
                }
                decl.dependencies.insert(target);
            }
        }
        references.sort_by_key(|r| r["span"][0].as_u64());
        for issue in report["diagnostics"].as_array().unwrap() {
            let code = field(issue, "code");
            match code {
                "type.mismatch" | "type.ambiguous" | "scope.limit" | "scope.unknown_binder" => {
                    return Err(self.error(code, field(issue, "origin")))
                }
                "document.duplicate" => {
                    return Err(self.error("module.ambiguous", field(issue, "origin")))
                }
                "scope.capture" => return Err(self.error("module.capture", field(issue, "origin"))),
                "scope.unbound" => return Err(self.error("module.unbound", field(issue, "origin"))),
                _ => (),
            }
        }
        let mut rows = vec![];
        for name in order {
            let decl = &declarations[name];
            let id = format!("{}.{name}", self.name);
            let mut closure = decl.dependencies.clone();
            for target in &decl.dependencies {
                let prior = closures
                    .get(target)
                    .ok_or_else(|| self.error("module.unbound", target))?;
                closure.extend(prior.iter().cloned());
            }
            let signature = if let Some(origin) = decl.statement {
                let [start, end] = index.span(origin);
                json!(self.source[start..end])
            } else {
                decl.row["type"].clone()
            };
            rows.push(json!({
                "id":id, "name":name, "form":decl.row["form"],"type":decl.row["type"],
                "signature":signature,"visibility":decl.row["visibility"], "exported":decl.exported,
                "dependencies":decl.dependencies,"closure":closure,"structures":decl.structures
            }));
            closures.insert(id, closure);
        }
        Ok((
            json!({"name":self.name,"path":self.path,"revision":graph["revision"],
            "imports":self.imports,"exports":exports,"declarations":rows,"references":references}),
            report,
        ))
    }
}

/// Link a compiler projection in isolation without introducing imports.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn standalone(source: &str) -> Result<(Value, Value), Error> {
    let unit = Unit::read("Projection.lath".into(), source.to_owned())?;
    if !unit.imports.is_empty() || !unit.exports.is_empty() || unit.name != "Projection" {
        return Err(unit.error("module.namespace", &unit.name));
    }
    unit.link(Imports::default(), &mut Closure::new(), true)
}

/// An isolated article exports no API. Preserve its written visibility
/// and local references without treating a private mathematical definition
/// as a public package signature. Explicit imports and exports need a project.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn isolated_manuscript(source: &str, path: &str) -> Result<(Value, Value), Error> {
    let mut unit = Unit::read("Projection.lath".into(), source.to_owned())?;
    unit.path = path.to_owned();
    if !unit.imports.is_empty() || !unit.exports.is_empty() {
        return Err(unit.error("module.namespace", &unit.name));
    }
    unit.link(Imports::default(), &mut Closure::new(), false)
}

/// Resolve exactly the supplied inventory. No implicit imports or traversal of
/// the surrounding checkout. The graph's order and fingerprint are portable.
pub fn resolve(root: &Path, files: &[String]) -> Result<Value, Error> {
    let mut units = BTreeMap::new();
    let (manifest, sources) = module_files::read(root, files)?;
    for (path, source) in sources {
        let unit = Unit::read(path, source)?;
        if units.contains_key(&unit.name) {
            return Err(unit.error("module.duplicate", &unit.name));
        }
        units.insert(unit.name.clone(), unit);
    }
    link(units, Some(&manifest), false, None)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) struct Package<'a> {
    pub path: &'a str,
    pub sources: &'a BTreeMap<String, String>,
    pub settings: &'a crate::settings::Settings,
}

/// Module names are local to a package. Imported dependency modules must
/// carry the direct package key. Prefix identities only after parsing local
/// headers and deriving the default namespace from the package-relative path.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn link_packages(
    packages: &[Package<'_>],
    manifest: Option<&str>,
) -> Result<Value, Error> {
    link_retaining(packages, manifest, None)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) fn link_retaining(
    packages: &[Package<'_>],
    manifest: Option<&str>,
    retain: Option<&mut Linked>,
) -> Result<Value, Error> {
    let mut units = BTreeMap::new();
    let mut scopes = BTreeMap::new();
    for package in packages {
        let scope = package.settings.package.as_ref().map(|p| p.name.as_str());
        for (path, source) in package.sources {
            let mut unit = Unit::read(path.clone(), source.clone())?;
            if let Some(name) = scope {
                unit.name = format!("{name}.{}", unit.name);
                scopes.insert(unit.name.clone(), (name, &package.settings.dependencies));
            }
            if !package.path.is_empty() {
                unit.path = format!("{}/{path}", package.path);
            }
            if units.contains_key(&unit.name) {
                return Err(unit.error("module.duplicate", &unit.name));
            }
            units.insert(unit.name.clone(), unit);
        }
    }
    let available: BTreeSet<_> = units.keys().cloned().collect();
    for (name, (package, dependencies)) in scopes {
        let unit = units.get_mut(&name).unwrap();
        for import in &mut unit.imports {
            let local = format!("{package}.{import}");
            let external = import
                .split_once('.')
                .is_some_and(|(dep, _)| dependencies.contains_key(dep))
                && available.contains(import);
            match (available.contains(&local), external) {
                (true, true) => return Err(problem("module.ambiguous", &unit.path, import)),
                (false, false) => return Err(problem("module.missing", &unit.path, import)),
                (true, false) => *import = local,
                (false, true) => (),
            }
        }
    }
    link(units, manifest, manifest.is_some(), retain)
}

fn link(
    mut units: BTreeMap<String, Unit>,
    manifest: Option<&str>,
    packaged: bool,
    mut retain: Option<&mut Linked>,
) -> Result<Value, Error> {
    let order = schedule(&units)?;
    let mut linked = BTreeMap::<String, Value>::new();
    let mut closures = BTreeMap::new();
    for name in &order {
        let unit = units.remove(name).unwrap();
        let local_prefix = if packaged {
            &name[..=name.find('.').expect("package namespace")]
        } else {
            ""
        };
        let mut imports = Imports::default();
        for dep in &unit.imports {
            for decl in linked[dep]["declarations"].as_array().unwrap() {
                imports.add(decl, local_prefix);
            }
        }
        let (row, resolution) = unit.link(imports, &mut closures, true)?;
        if let Some(views) = &mut retain {
            views.insert(name.clone(), (unit.source, resolution));
        }
        linked.insert(name.clone(), row);
    }
    let modules: Vec<_> = order
        .iter()
        .map(|name| linked.remove(name).unwrap())
        .collect();
    let mut report = json!({"version":1,"verified":false,"complete":true,
        "manifestSha256":manifest, "instanceOwner":"lath.catalog.v1","order":order,"modules":modules});
    report["fingerprint"] = json!(sha256(&serde_json::to_vec(&report).unwrap()));
    Ok(report)
}
