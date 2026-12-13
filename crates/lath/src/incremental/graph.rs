//! Link through the same local resolver as a clean project build. In-memory
//! snapshots have no lock authority. A graph can never provide proof credit.

use super::{digest, Snapshot};
use crate::{module_files::linux, modules, parser, settings::Settings, Error};
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub(super) fn mode(input: &Snapshot) -> Result<&'static str, Error> {
    let paths: Vec<_> = input.sources.keys().cloned().collect();
    linux::paths(&paths)?;
    let mut left = linux::TOTAL_LIMIT;
    let mut linked = false;
    for (path, source) in &input.sources {
        left = left
            .checked_sub(source.len())
            .filter(|_| source.len() as u64 <= linux::FILE_LIMIT)
            .ok_or_else(|| Error::new(0, format!("module.limit: {path}")))?;
        let tree = parser::parse(source, "document")?;
        // A recovery tree cannot establish whether a file was independent.
        if !tree.complete {
            let pos = tree.diagnostics.first().map_or(0, |item| item.span[0]);
            return Err(Error::new(pos, format!("syntax.invalid: {path}")));
        }
        if let Some(item) = tree
            .ast
            .iter()
            .find(|node| matches!(node.kind.as_str(), "cite" | "bibliography"))
        {
            // Buffers cannot authenticate external bibliography entries.
            let offset = tree.syntax[item.origin].span[0];
            return Err(Error::new(offset, format!("incremental.paper: {path}")));
        }
        linked |= tree
            .syntax
            .iter()
            .any(|s| matches!(s.kind, "module" | "dependency"));
    }
    Ok(if linked { "modules" } else { "standalone" })
}

pub(super) fn link(input: &Snapshot) -> Result<Value, Error> {
    let settings = Settings {
        budget: input.budget,
        ..Settings::default()
    };
    let package = modules::Package {
        path: "",
        sources: &input.sources,
        settings: &settings,
    };
    modules::link_packages(&[package], None)
}

pub(super) fn documents(graph: &Value, environment: &str) -> Vec<Value> {
    let mut scopes = BTreeMap::new();
    let mut documents = Vec::new();
    // The linker gives a dependency-first topological order. Include all
    // searched imports, even those providing no selected name or instance.
    for module in graph["modules"].as_array().into_iter().flatten() {
        let mut imports = BTreeMap::new();
        for name in module["imports"].as_array().into_iter().flatten() {
            let name = name.as_str().expect("linked import");
            imports.insert(name, &scopes[name]);
        }
        let bindings = json!({"inputs":environment,"imports":imports,
            "declarations":module["declarations"],"module":digest(module)});
        let fingerprint = digest(&bindings);
        scopes.insert(
            module["name"].as_str().expect("linked unit"),
            fingerprint.clone(),
        );
        documents.push(json!({"path":module["path"],"revision":module["revision"],
            "state":"incomplete","verified":false,"diagnostics":[],"report":null,
            "fingerprint":fingerprint,"bindings":bindings}));
    }
    documents
}
