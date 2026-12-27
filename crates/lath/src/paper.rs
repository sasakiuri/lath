//! A read-only paper from one locked project. Labels and formula ranges
//! describe the same source graph used for checking. Never accept a stored
//! declaration verdict or a string of executable typesetting commands.

pub(crate) mod claims;
mod html;
mod latex;
mod preview;
pub(crate) use preview::preview;
mod render;

use crate::{packages, parser, settings::sha256, source, worker::Worker, Error};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;

type Result<T> = std::result::Result<T, Error>;
type Span = [usize; 2];

#[derive(Clone)]
pub(crate) struct Unit {
    pub(crate) name: String,
    pub(crate) path: String,
    pub(crate) source: String,
    pub(crate) link: Value,
    pub(crate) resolution: Value,
}

fn problem(code: &str, detail: &str) -> Error {
    Error::new(0, format!("document.{code}: {detail}"))
}

fn name(text: &str) -> bool {
    matches!(source::scan(text).as_slice(), [t] if parser::token_kind(*t, text) == "NAME")
}

struct Bibliography {
    info: Value,
    entries: Vec<(String, String)>,
    index: BTreeMap<String, usize>,
}

impl Bibliography {
    // The project lock authenticates the path in the exact manifest. Its
    // final component binds a logical name to the hash of the actual bytes.
    // Neither a citation nor the file contents can select a path or tool.
    fn load(receipt: &Value, bytes: Option<&[u8]>) -> Result<Option<Self>> {
        let Some(path) = receipt["settings"]["bibliography"].as_str() else {
            return Ok(None);
        };
        let bytes = bytes.ok_or_else(|| problem("unresolved", path))?;
        let digest = sha256(bytes);
        let file = path.rsplit('/').next().unwrap();
        let key = file
            .strip_suffix(&format!(".{digest}.bib"))
            .filter(|s| name(s))
            .ok_or_else(|| problem("stale", path))?;
        if receipt["inputs"][path] != digest {
            return Err(problem("stale", path));
        }
        let (version, resource, entries): (u32, String, Vec<(String, String)>) =
            serde_json::from_slice(bytes).map_err(|_| problem("bibliography", path))?;
        if version != 1 || entries.is_empty() {
            return Err(problem("bibliography", path));
        }
        if resource != key {
            return Err(problem("unresolved", key));
        }
        let mut index = BTreeMap::new();
        for (i, (id, text)) in entries.iter().enumerate() {
            if !name(id) || text.trim().is_empty() {
                return Err(problem("bibliography", path));
            }
            if index.insert(id.clone(), i).is_some() {
                return Err(problem("duplicate", id));
            }
        }
        let pin = sha256(&serde_json::to_vec(&(1, key, &entries)).unwrap());
        Ok(Some(Self {
            info: json!({"name":key, "path":path, "sha256":pin,
                "resourceSha256":digest, "entries":entries,
                "processor":"lath.paper.index.v1"}),
            entries,
            index,
        }))
    }
}

// A unit's node IDs are local. Never combine maps indexed by a bare MIR
// ID from different units. This index only sees freshly linked compiler data.
struct Graph<'a> {
    unit: &'a Unit,
    nodes: HashMap<&'a str, &'a Value>,
    edges: HashMap<(&'a str, &'a str), Vec<&'a str>>,
    spans: HashMap<&'a str, Span>,
    references: BTreeMap<Span, &'a str>,
}

fn field<'a>(row: &'a Value, key: &str) -> &'a str {
    row[key].as_str().expect("compiler string field")
}

fn span(row: &Value) -> Span {
    let pair = &row["span"];
    [
        pair[0].as_u64().unwrap() as usize,
        pair[1].as_u64().unwrap() as usize,
    ]
}

impl<'a> Graph<'a> {
    fn new(unit: &'a Unit) -> Self {
        let mir = &unit.resolution["mir"];
        let mut edges = HashMap::new();
        for edge in mir["edges"].as_array().unwrap() {
            let key = (field(edge, "from"), field(edge, "role"));
            edges
                .entry(key)
                .or_insert_with(Vec::new)
                .push(field(edge, "to"));
        }
        Self {
            unit,
            edges,
            nodes: mir["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .map(|r| (field(r, "id"), r))
                .collect(),
            spans: mir["syntax"]
                .as_array()
                .unwrap()
                .iter()
                .map(|r| (field(r, "id"), span(r)))
                .collect(),
            references: unit.link["references"]
                .as_array()
                .unwrap()
                .iter()
                .map(|r| (span(r), field(r, "target")))
                .collect(),
        }
    }

    fn items(&self) -> impl Iterator<Item = &'a Value> {
        self.unit.resolution["mir"]["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|r| matches!(field(r, "kind"), "paper" | "declaration"))
    }

    fn range(&self, id: &str) -> Span {
        self.spans[field(self.nodes[id], "origin")]
    }

    fn targets<'b>(&'b self, id: &'b str, role: &'b str) -> &'b [&'a str] {
        self.edges
            .get(&(id, role))
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    fn error(&self, id: &str, code: &str) -> Error {
        let [a, b] = self.range(id);
        Error::new(
            a,
            format!("document.{code}: {} {} [{a},{b})", self.unit.path, id),
        )
    }

    fn one(&self, id: &str, role: &str) -> Result<&'a str> {
        match self.targets(id, role) {
            [key] => Ok(key),
            _ => Err(self.error(id, "formula")),
        }
    }

    fn qualified(&self, label: &str) -> String {
        format!("{}.{}", self.unit.name, label)
    }

    fn reference(&self, id: &str) -> Result<String> {
        // Local displays need no package export. External declarations must
        // be the exact occurrence resolved by the project visibility pass.
        if let [key] = self.targets(id, "target") {
            let target = self.nodes[key];
            return Ok(self.qualified(field(
                target,
                if target["kind"] == "paper" {
                    "value"
                } else {
                    "name"
                },
            )));
        }
        let [start, end] = self.range(id);
        let mut targets = self
            .references
            .range([start, 0]..[end, 0])
            .filter(|([_, b], _)| *b <= end)
            .map(|(_, target)| *target);
        match (targets.next(), targets.next()) {
            (Some(t), None) => Ok(t.to_owned()),
            _ => Err(self.error(id, "unresolved")),
        }
    }
}

struct Index {
    labels: BTreeMap<String, usize>,
    bibliography: Option<Bibliography>,
}

impl Index {
    fn bind(graphs: &[Graph<'_>], book: Option<Bibliography>) -> Result<Self> {
        Self::bind_project(graphs, book, &BTreeSet::new())
    }

    fn bind_project(
        graphs: &[Graph<'_>],
        mut book: Option<Bibliography>,
        exported: &BTreeSet<&str>,
    ) -> Result<Self> {
        let mut metadata = BTreeSet::new();
        let mut section = false;
        let mut labels = BTreeMap::new();
        let mut links = BTreeSet::new();
        let mut bound = false;
        for graph in graphs {
            for row in graph.items() {
                let id = field(row, "id");
                let form = field(row, "form");
                let value = field(
                    row,
                    if row["kind"] == "declaration" {
                        "name"
                    } else {
                        "value"
                    },
                );
                match form {
                    "title" | "author" | "abstract" => {
                        if section {
                            return Err(graph.error(id, "metadata"));
                        }
                        if form != "author" && !metadata.insert(form) {
                            return Err(graph.error(id, "duplicate"));
                        }
                    }
                    "section" => section = true,
                    "subsection" if !section => return Err(graph.error(id, "subsection")),
                    "bibliography" => {
                        if bound {
                            return Err(graph.error(id, "duplicate"));
                        }
                        let b = book
                            .as_mut()
                            .filter(|b| b.info["name"] == value)
                            .ok_or_else(|| graph.error(id, "unresolved"))?;
                        b.info["id"] = json!(id);
                        b.info["unit"] = json!(graph.unit.name);
                        bound = true;
                    }
                    "cite" | "reference" => {
                        let target = if form == "reference" {
                            graph.reference(id)?
                        } else {
                            if !book.as_ref().is_some_and(|b| b.index.contains_key(value)) {
                                return Err(graph.error(id, "unresolved"));
                            }
                            value.to_owned()
                        };
                        if !links.insert((form, target)) {
                            return Err(graph.error(id, "duplicate"));
                        }
                    }
                    "prose" | "subsection" => (),
                    _ => {
                        let index = labels.len() + 1;
                        if labels.insert(graph.qualified(value), index).is_some() {
                            return Err(graph.error(id, "duplicate"));
                        }
                    }
                }
            }
        }
        if !bound && links.iter().any(|(form, _)| *form == "cite") {
            return Err(problem("unresolved", "missing bibliography binding"));
        }
        for (form, key) in links {
            if form == "reference" && !labels.contains_key(&key) && !exported.contains(key.as_str())
            {
                return Err(problem("unresolved", &key));
            }
        }
        Ok(Self {
            labels,
            bibliography: book.filter(|_| bound),
        })
    }
}

/// Validate journal metadata per package. Only occurrences resolved by
/// the module linker can refer to another package's public declaration.
pub(crate) fn check_project(
    receipt: &Value,
    units: &[Unit],
    resource: Option<&[u8]>,
) -> Result<()> {
    let root = field(&receipt["settings"]["package"], "name");
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    let mut exported = BTreeSet::new();
    for unit in units {
        let (package, _) = unit
            .name
            .split_once('.')
            .ok_or_else(|| problem("unresolved", &unit.name))?;
        groups.entry(package).or_default().push(Graph::new(unit));
        for name in unit.link["exports"].as_array().unwrap() {
            exported.insert(name.as_str().unwrap());
        }
    }
    for (package, graphs) in groups {
        let book = if package == root {
            Bibliography::load(receipt, resource)?
        } else {
            None
        };
        Index::bind_project(&graphs, book, &exported)?;
    }
    Ok(())
}

fn article(
    graphs: &[Graph<'_>],
    index: Index,
    verdicts: BTreeMap<String, Value>,
    receipt: &Value,
    diagnostics: Value,
    reading: bool,
) -> Result<Value> {
    let mut result = render::document(graphs, &index, &verdicts)?;
    if reading {
        html::attach(graphs, &index, &verdicts, receipt, None, &mut result)?;
    }
    result["diagnostics"] = diagnostics;
    result["format"] = json!("lath.paper");
    result["version"] = json!(1);
    result["snapshot"] = receipt["snapshot"].clone();
    result["lockSha256"] = receipt["lockSha256"].clone();
    result["claims"] = Value::Object(verdicts.into_iter().collect());
    result["bibliography"] = index.bibliography.map_or(Value::Null, |book| book.info);
    Ok(result)
}

/// A memory unit supplies no package imports, bibliography or approval.
/// Keep the linker's isolated namespace while recording the actual logical
/// source path in origins. A session rechecks its attestation before reply.
pub(crate) fn standalone(
    source: &str,
    path: &str,
    receipt: &Value,
    worker: Option<&mut Worker>,
    reading: bool,
) -> Result<Value> {
    let (link, resolution) = crate::modules::isolated_manuscript(source, path)?;
    if receipt["mode"] != "standalone"
        || receipt["revisions"][path] != link["revision"]
        || !receipt["snapshot"].is_string()
    {
        return Err(problem("stale", path));
    }
    let units = [Unit {
        name: field(&link, "name").to_owned(),
        path: path.to_owned(),
        source: source.to_owned(),
        link,
        resolution,
    }];
    let graphs = [Graph::new(&units[0])];
    let index = Index::bind(&graphs, None)?;
    let budget = receipt["settings"]["budget"]
        .as_u64()
        .and_then(|n| u16::try_from(n).ok())
        .filter(|n| *n <= 4096)
        .ok_or_else(|| problem("stale", path))?;
    let diagnostics = if worker.is_some() {
        json!([])
    } else {
        json!([{"code":"paper.backend_unavailable"}])
    };
    let verdicts = claims::assess(worker, &units, &[], budget)?;
    article(&graphs, index, verdicts, receipt, diagnostics, reading)
}

/// Typeset the root package in deterministic module order. A trusted
/// (original UTF-8 revision, axiom name) pair authorizes a premise only.
/// Without a live worker a draft cannot acquire a positive proof status.
pub fn render(
    root: &Path,
    worker: Option<&mut Worker>,
    approvals: &[(&str, &str)],
) -> Result<Value> {
    render_session(root, worker, approvals, None, false)
}

/// Produce the matching offline HTML and TeX views from one checked input.
pub fn render_html(
    root: &Path,
    worker: Option<&mut Worker>,
    approvals: &[(&str, &str)],
) -> Result<Value> {
    render_session(root, worker, approvals, None, true)
}

// A service receipt describes the originally acquired input, before the
// linker elaborates individual declarations. Compare both captures before
// consuming proof evidence, including any request-local budget override.
pub(crate) fn render_session(
    root: &Path,
    mut worker: Option<&mut Worker>,
    approvals: &[(&str, &str)],
    expected: Option<&Value>,
    reading: bool,
) -> Result<Value> {
    let (report, active) =
        packages::with_manuscript(root, |mut receipt, mut views, resource, executable| {
            if let Some(expected) = expected {
                for key in [
                    "manifestSha256",
                    "lockSha256",
                    "environmentSha256",
                    "revisions",
                    "inputs",
                ] {
                    if receipt[key].is_null() || expected[key] != receipt[key] {
                        return Err(problem("stale", key));
                    }
                }
                if let Some(n) = expected["settings"]["budgetOverride"].as_u64() {
                    receipt["settings"]["budgetOverride"] = json!(n);
                    receipt["settings"]["budget"] = json!(n);
                }
                if expected["mode"] != "project" || expected["settings"] != receipt["settings"] {
                    return Err(problem("stale", "settings"));
                }
            }
            let book = Bibliography::load(&receipt, resource)?;
            let mut units = Vec::new();
            let prefix = format!("{}.", field(&receipt["settings"]["package"], "name"));
            let mut ordered = receipt["modules"].take();
            for link in ordered.as_array_mut().unwrap().drain(..) {
                let name = field(&link, "name").to_owned();
                let path = field(&link, "path").to_owned();
                let (source, resolution) =
                    views.remove(&name).ok_or_else(|| problem("stale", &name))?;
                if resolution["mir"]["revision"] != link["revision"]
                    || receipt["revisions"][&path] != link["revision"]
                {
                    return Err(problem("stale", &path));
                }
                units.push(Unit {
                    name,
                    path,
                    source,
                    link,
                    resolution,
                });
            }
            let graphs: Vec<_> = units
                .iter()
                .filter(|u| u.name.starts_with(&prefix))
                .map(Graph::new)
                .collect();
            if graphs.is_empty() {
                return Err(problem("unresolved", "empty manuscript"));
            }
            let index = Index::bind(&graphs, book)?;
            let budget = receipt["settings"]["budget"].as_u64().unwrap() as u16;
            let supplied = worker.is_some();
            let session = worker.as_deref_mut().filter(|w| w.bound_to(executable));
            let active = session.as_ref().map(|_| executable.to_owned());
            let verdicts = claims::assess(session, &units, approvals, budget)?;
            let diagnostics = if active.is_some() {
                json!([])
            } else if supplied {
                json!([{"code":"paper.session_revoked"}])
            } else {
                json!([{"code":"paper.backend_unavailable"}])
            };
            Ok((
                article(&graphs, index, verdicts, &receipt, diagnostics, reading)?,
                active,
            ))
        })?;
    // A dead, changed or cancelled worker revokes even earlier replies in
    // the same session. Make a draft from scratch, with no cached evidence.
    if let (Some(image), Some(w)) = (active, worker) {
        if !w.bound_to(&image) {
            let mut draft = render_session(root, None, approvals, expected, reading)?;
            if draft["snapshot"] != report["snapshot"] {
                return Err(problem("stale", "project snapshot"));
            }
            draft["diagnostics"] = json!([{"code":"paper.session_revoked"}]);
            return Ok(draft);
        }
    }
    Ok(report)
}

#[cfg(test)]
mod tests;
