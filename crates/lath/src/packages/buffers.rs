//! Unsaved source bytes may replace an existing linked unit in memory.
//! Keep the disk lock and capture immutable. No client key becomes a path.
use super::{digest, error, join, linux, modules, sha256, Error, Project};
use serde_json::{json, Value};
use std::{collections::BTreeMap, sync::Arc};

pub(crate) type Buffers = BTreeMap<String, Arc<str>>;

impl Project {
    pub(crate) fn buffer_input(&self, base: &Value, buffers: &Buffers) -> Result<Value, Error> {
        let mut receipt = base.clone();
        if buffers.is_empty() {
            return Ok(receipt);
        }
        let mut before = 0;
        let mut after = 0;
        let mut seen = 0;
        for (path, package) in &self.capture.members {
            for (local, source) in &package.sources {
                let unit = join(path, local);
                let Some(text) = buffers.get(&unit) else {
                    continue;
                };
                if text.len() as u64 > linux::FILE_LIMIT {
                    return Err(error("package.limit", &unit));
                }
                // Aliased packages must agree at all occurrences. A single
                // buffer cannot authorize editing the other physical copies.
                if self
                    .capture
                    .members
                    .values()
                    .filter(|m| m.name() == package.name())
                    .count()
                    != 1
                {
                    return Err(error("package.conflict", &unit));
                }
                let revision = json!(sha256(text.as_bytes()));
                if path.is_empty() {
                    receipt["inputs"][local] = revision.clone();
                }
                receipt["revisions"][&unit] = revision;
                before += source.len();
                after += text.len();
                seen += 1;
            }
        }
        if seen != buffers.len() {
            return Err(error("package.unsafe_path", "unknown buffer"));
        }
        self.capture.resized("buffers", before, after)?;
        // Bind even a dependency edit to the original lock. This snapshot
        // is distinct from one created by saving and refreshing a project.
        let original = receipt.as_object_mut().unwrap().remove("snapshot").unwrap();
        receipt["baseSnapshot"] = original;
        receipt["snapshot"] = json!(digest(&receipt));
        Ok(receipt)
    }

    pub(crate) fn link_buffers(
        &self,
        buffers: &Buffers,
    ) -> Result<(Value, modules::Linked), Error> {
        let root = &self.capture.members[""];
        let mut packages = self.capture.packages(&root.sources);
        let mut replacements = BTreeMap::new();
        for p in &packages {
            for local in p.sources.keys() {
                if let Some(source) = buffers.get(&join(p.path, local)) {
                    let map = replacements
                        .entry(p.path)
                        .or_insert_with(|| p.sources.clone());
                    map.insert(local.clone(), source.to_string());
                }
            }
        }
        for package in &mut packages {
            if let Some(map) = replacements.get(package.path) {
                package.sources = map;
            }
        }
        let mut views = modules::Linked::new();
        let graph = modules::link_retaining(
            &packages,
            root.config.manifest_sha256.as_deref(),
            Some(&mut views),
        )?;
        Ok((graph, views))
    }
}
