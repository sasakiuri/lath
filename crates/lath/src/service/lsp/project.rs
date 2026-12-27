//! Navigation is a projection of the linked declarations and their exact
//! source occurrences. A client URI is only a key into this closed set.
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
use std::{collections::BTreeMap, fmt::Write, path::Path};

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
}

pub(super) struct Project {
    disk: packages::Project,
    receipt: Value,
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
        let (graph, linked) = disk.link()?;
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
        for d in projection::catalog(&units, &[])? {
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
            definitions.push(Definition { file, row, span });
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
        disk.check()?;
        Ok(Self {
            disk,
            receipt,
            units,
            files,
            by_uri,
            definitions,
        })
    }

    pub fn contains(&self, uri: &str) -> bool {
        self.by_uri.contains_key(uri)
    }

    pub fn identify(&self, uri: &str, source: &str) -> Option<(String, &Value)> {
        let u = &self.units[*self.by_uri.get(uri)?];
        (u.source == source).then(|| (u.path.clone(), &self.receipt))
    }

    pub fn current(&self) -> bool {
        self.disk.check().is_ok()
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
