//! Navigation is a projection of the linked declarations and their exact
//! source occurrences. A client URI is only a key into this closed set.
mod impact;

use super::{
    super::{format, select},
    text::{Document, Lines},
};
use crate::{
    packages,
    paper::{claims::projection, Unit},
    Error,
};
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    fmt::Write,
    path::Path,
    sync::{Arc, OnceLock},
};

type Span = [usize; 2];

struct File {
    uri: String,
    lines: Lines,
    // Map a start byte to the exclusive end and declaration index.
    hits: BTreeMap<usize, (usize, usize)>,
}

struct Definition {
    file: usize,
    row: usize,
    span: Span,
    fingerprint: String,
    direct: Vec<usize>,
}

struct Base {
    disk: packages::Project,
    receipt: Value,
    index: Index,
}

/// Immutable across jobs. Only the worker parses an overlay, and all
/// documents in one generation share the same link result, including errors.
pub(super) struct Project {
    base: Arc<Base>,
    receipt: Value,
    edits: packages::Buffers,
    overlay: OnceLock<Result<Index, Error>>,
}

pub(super) struct Index {
    units: Vec<Unit>,
    files: Vec<File>,
    by_uri: BTreeMap<String, usize>,
    definitions: Vec<Definition>,
}

fn invalid() -> Error {
    Error::new(0, "Incomplete project navigation index")
}

fn file_uri(path: &Path) -> Result<String, Error> {
    let mut uri = String::from("file://");
    for b in path.to_str().ok_or_else(invalid)?.bytes() {
        if b.is_ascii_alphanumeric() || b"/-_.~".contains(&b) {
            uri.push(char::from(b));
        } else {
            write!(uri, "%{b:02X}").unwrap();
        }
    }
    if uri.len() > 8192 {
        return Err(invalid());
    }
    Ok(uri)
}

impl Project {
    pub fn open(root: &Path) -> Result<Self, Error> {
        let disk = packages::Project::open(root)?;
        let receipt = disk.input()?;
        let index = Index::new(&disk, &receipt, disk.link()?)?;
        disk.check()?;
        let base = Arc::new(Base {
            disk,
            receipt: receipt.clone(),
            index,
        });
        Ok(Self {
            base,
            receipt,
            edits: packages::Buffers::new(),
            overlay: OnceLock::new(),
        })
    }

    pub fn contains(&self, uri: &str) -> bool {
        self.base.index.by_uri.contains_key(uri)
    }

    fn original(&self, uri: &str) -> Option<&Unit> {
        let index = &self.base.index;
        index.units.get(*index.by_uri.get(uri)?)
    }

    pub fn identify(&self, uri: &str, source: &str) -> Option<(String, &Value)> {
        let u = self.original(uri)?;
        let expected = self
            .edits
            .get(&u.path)
            .map_or(u.source.as_str(), AsRef::as_ref);
        (source == expected).then(|| (u.path.clone(), &self.receipt))
    }

    pub fn current(&self) -> bool {
        self.base.disk.check().is_ok()
    }

    pub fn update(
        self: &Arc<Self>,
        uri: &str,
        source: Option<&str>,
    ) -> Result<Arc<Self>, &'static str> {
        let unit = self.original(uri).ok_or("Unknown project unit")?;
        let source = source.filter(|&text| text != unit.source);
        if self.edits.get(&unit.path).map(AsRef::as_ref) == source {
            return Ok(self.clone());
        }
        let mut edits = self.edits.clone();
        match source {
            Some(text) => {
                edits.insert(unit.path.clone(), Arc::from(text));
            }
            None => {
                edits.remove(&unit.path);
            }
        }
        let receipt = self
            .base
            .disk
            .buffer_input(&self.base.receipt, &edits)
            .map_err(|_| "Project buffer exceeds a limit or selects a shared package")?;
        Ok(Arc::new(Self {
            base: self.base.clone(),
            receipt,
            edits,
            overlay: OnceLock::new(),
        }))
    }

    pub fn diagnostics(&self, doc: &Document) -> Value {
        let (state, diagnostics) = match self.index() {
            Ok(index) => {
                let unit = &index.units[index.by_uri[&doc.uri]];
                let entries = select::items(&unit.resolution["diagnostics"]);
                let state = if entries.iter().any(|d| d["code"] == "proof.hole") {
                    "incomplete"
                } else {
                    "unchecked"
                };
                (
                    state,
                    entries
                        .iter()
                        .map(|entry| {
                            let mut d = super::views::diagnostic(doc, entry);
                            if !d["message"].is_string() {
                                d["message"] = match entry["code"].as_str() {
                                    Some("proof.hole") => json!("This proof still needs a reason"),
                                    Some(code) => json!(code),
                                    None => json!("Check the highlighted source"),
                                };
                            }
                            d
                        })
                        .collect(),
                )
            }
            Err(error) => {
                let code = error
                    .message
                    .split_once(": ")
                    .map_or("project.unlinked", |(c, _)| c);
                (
                    "unavailable",
                    vec![super::views::diagnostic(
                        doc,
                        &json!({
                            "code":code, "message":"The current project sources cannot be linked"
                        }),
                    )],
                )
            }
        };
        let mut status = doc.status(state);
        status["diagnostics"] = Value::Array(diagnostics);
        status
    }

    pub fn index(&self) -> Result<&Index, &Error> {
        if self.edits.is_empty() {
            return Ok(&self.base.index);
        }
        self.overlay
            .get_or_init(|| {
                let disk = &self.base.disk;
                Index::new(disk, &self.receipt, disk.link_buffers(&self.edits)?)
            })
            .as_ref()
    }
}

impl Index {
    fn new(
        disk: &packages::Project,
        receipt: &Value,
        (graph, linked): (Value, crate::modules::Linked),
    ) -> Result<Self, Error> {
        let units = format::units(&graph["modules"], linked).map_err(|_| invalid())?;
        let mut files = Vec::new();
        let mut by_uri = BTreeMap::new();
        let mut indices = BTreeMap::new();
        for (i, unit) in units.iter().enumerate() {
            let uri = file_uri(&disk.root().join(&unit.path))?;
            if by_uri.insert(uri.clone(), i).is_some()
                || indices.insert(unit.name.as_str(), i).is_some()
                || receipt["revisions"][&unit.path] != unit.link["revision"]
            {
                return Err(invalid());
            }
            files.push(File {
                uri,
                lines: Lines::new(&unit.source),
                hits: BTreeMap::new(),
            });
        }

        // The paper checker independently reconciles each declaration's
        // source label, MIR edges and the linker's dependency identities.
        let mut ids = BTreeMap::new();
        let mut definitions = Vec::new();
        let catalog = projection::catalog(&units, &[])?;
        for d in &catalog {
            let file = *indices.get(d.unit.name.as_str()).ok_or_else(invalid)?;
            let row = files[file].hits.len();
            let span @ [start, end] = d.name_span;
            let index = definitions.len();
            if d.unit.link["declarations"][row]["id"] != d.id
                || ids.insert(d.id, index).is_some()
                || files[file].hits.insert(start, (end, index)).is_some()
            {
                return Err(invalid());
            }
            definitions.push(Definition {
                file,
                row,
                span,
                fingerprint: impact::fingerprint(d, &catalog),
                direct: d.direct.iter().copied().collect(),
            });
        }
        // Include resolved paper references as well as mathematical uses.
        for (file, unit) in units.iter().enumerate() {
            for r in select::items(&unit.link["references"]) {
                let [start, end] = select::span(&r["span"]).ok_or_else(invalid)?;
                let id = r["target"].as_str().ok_or_else(invalid)?;
                let index = *ids.get(id).ok_or_else(invalid)?;
                let d = &definitions[index];
                let target = &units[d.file].link["declarations"][d.row];
                if (file != d.file && target["exported"] != true)
                    || unit.source.get(start..end) != r["name"].as_str()
                    || files[file].hits.insert(start, (end, index)).is_some()
                {
                    return Err(invalid());
                }
            }
            let mut last = 0;
            for (&start, &(end, _)) in &files[file].hits {
                if start < last || start >= end {
                    return Err(invalid());
                }
                last = end;
            }
        }
        Ok(Self {
            units,
            files,
            by_uri,
            definitions,
        })
    }

    fn at(&self, uri: &str, byte: usize) -> Option<(usize, Span)> {
        let file = &self.files[*self.by_uri.get(uri)?];
        let (&start, &(end, index)) = file.hits.range(..=byte).next_back()?;
        (byte < end).then_some((index, [start, end]))
    }

    fn location(&self, file: usize, [start, end]: Span) -> Option<Value> {
        let f = &self.files[file];
        let source = &self.units[file].source;
        Some(
            json!({"uri":f.uri,"range":{"start":f.lines.position(source, start)?,
            "end":f.lines.position(source, end)?}}),
        )
    }

    pub fn definition(&self, uri: &str, byte: usize) -> Option<Value> {
        let d = &self.definitions[self.at(uri, byte)?.0];
        self.location(d.file, d.span)
    }

    pub fn references(&self, uri: &str, byte: usize, include: bool) -> Option<Value> {
        let Some((index, _)) = self.at(uri, byte) else {
            return Some(json!([]));
        };
        let d = &self.definitions[index];
        let mut locations = Vec::new();
        for &file in self.by_uri.values() {
            for (&start, &(end, target)) in &self.files[file].hits {
                if target == index && (include || file != d.file || start != d.span[0]) {
                    locations.push(self.location(file, [start, end])?);
                }
            }
        }
        Some(Value::Array(locations))
    }

    pub fn hover(&self, doc: &Document, byte: usize) -> Option<Value> {
        let (index, span) = self.at(&doc.uri, byte)?;
        let d = &self.definitions[index];
        let row = &self.units[d.file].link["declarations"][d.row];
        let value = format!(
            "{} {}\n{}",
            row["form"].as_str()?,
            row["id"].as_str()?,
            row["signature"].as_str()?.trim()
        );
        let mut data = doc.status("unchecked");
        data["identity"] = row["id"].clone();
        data["visibility"] = row["visibility"].clone();
        data["exported"] = row["exported"].clone();
        Some(
            json!({"contents":{"kind":"plaintext","value":value},"range":doc.range(span)?,"data":data}),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uris_encode_reserved_characters_and_utf8() {
        assert_eq!(
            file_uri(Path::new("/α/Step #1%?.lath")).unwrap(),
            "file:///%CE%B1/Step%20%231%25%3F.lath"
        );
    }
}
