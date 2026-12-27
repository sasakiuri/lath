//! The parser owns byte spans. Convert them only at the UTF-16 boundary.
//! No URI in an editor message grants access to a host path.
use super::project::Project;
use crate::packages;
use serde_json::{json, Value};
use std::sync::Arc;

const LIMIT: usize = 4 * 1024 * 1024;

pub(super) struct Document {
    pub uri: String,
    pub unit: String,
    pub source: String,
    pub version: i32,
    pub generation: u64,
    pub revision: String,
    pub snapshot: String,
    pub budget: u16,
    pub lines: Lines,
    pub project: Option<Arc<Project>>,
}

fn unit(uri: &str) -> Option<String> {
    if uri.len() > 8192 || uri.chars().any(char::is_control) {
        return None;
    }
    let (scheme, rest) = uri.split_once(':')?;
    if !scheme.starts_with(|c: char| c.is_ascii_alphabetic())
        || !scheme
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "+-.".contains(c))
    {
        return None;
    }
    let name = rest.split(['?', '#']).next()?.rsplit('/').next()?;
    let mut bytes = name.bytes();
    let mut raw = vec![];
    while let Some(byte) = bytes.next() {
        raw.push(if byte == b'%' {
            let a = (bytes.next()? as char).to_digit(16)?;
            let b = (bytes.next()? as char).to_digit(16)?;
            (16 * a + b) as u8
        } else {
            byte
        });
    }
    let name = String::from_utf8(raw).ok()?;
    (!matches!(name.as_str(), "" | "." | "..")
        && !name.chars().any(char::is_control)
        && !name.contains(['/', '\\', ':'])
        && !name.ends_with(".lean"))
    .then_some(name)
}

impl Document {
    pub fn new(
        uri: &str,
        version: i32,
        generation: u64,
        source: String,
        project: Option<Arc<Project>>,
    ) -> Result<Self, &'static str> {
        let standalone;
        let (unit, receipt) = if let Some(p) = &project {
            p.identify(uri, &source)
                .ok_or("Buffer differs from the locked project")?
        } else {
            let unit = unit(uri).ok_or("Expected a Lath document URI")?;
            standalone = packages::memory(&source, &unit, None)
                .map_err(|_| "Document exceeds the source limit or its snapshot is unavailable")?;
            (unit, &standalone)
        };
        let revision = receipt["revisions"][&unit]
            .as_str()
            .ok_or("Missing source revision")?
            .into();
        let snapshot = receipt["snapshot"]
            .as_str()
            .ok_or("Missing snapshot")?
            .into();
        let budget = receipt["settings"]["budget"]
            .as_u64()
            .and_then(|n| u16::try_from(n).ok())
            .ok_or("Missing proof budget")?;
        Ok(Self {
            uri: uri.into(),
            unit,
            version,
            generation,
            revision,
            snapshot,
            budget,
            project,
            lines: Lines::new(&source),
            source,
        })
    }

    pub fn current(&self) -> bool {
        if let Some(p) = &self.project {
            return p.current();
        }
        packages::memory(&self.source, &self.unit, None).is_ok_and(|receipt| {
            receipt["snapshot"] == self.snapshot
                && receipt["revisions"][&self.unit] == self.revision
        })
    }

    pub fn status(&self, state: &str) -> Value {
        let mode = if self.project.is_some() {
            "project"
        } else {
            "standalone"
        };
        json!({"uri":self.uri,"unit":self.unit,"mode":mode,"version":self.version,
            "revision":self.revision,"snapshot":self.snapshot,"state":state,"verified":state=="verified"})
    }

    pub fn range(&self, [start, end]: [usize; 2]) -> Option<Value> {
        self.source.get(start..end)?;
        Some(json!({"start": self.lines.position(&self.source, start)?,
            "end": self.lines.position(&self.source, end)?}))
    }
}

pub(super) struct Lines(Vec<usize>);

impl Lines {
    pub(super) fn new(source: &str) -> Self {
        let mut starts = vec![0];
        for (i, byte) in source.bytes().enumerate() {
            if byte == b'\n' || (byte == b'\r' && source.as_bytes().get(i + 1) != Some(&b'\n')) {
                starts.push(i + 1);
            }
        }
        Lines(starts)
    }

    fn line<'s>(&self, source: &'s str, index: usize) -> Option<&'s str> {
        let start = *self.0.get(index)?;
        let end = self.0.get(index + 1).copied().unwrap_or(source.len());
        Some(source.get(start..end)?.trim_end_matches(['\r', '\n']))
    }

    pub fn position(&self, source: &str, byte: usize) -> Option<Value> {
        let line = self.0.partition_point(|&start| start <= byte) - 1;
        let character = self
            .line(source, line)?
            .get(..byte - self.0[line])?
            .encode_utf16()
            .count();
        Some(json!({"line":line,"character":character}))
    }

    pub fn offset(&self, source: &str, position: &Value) -> Option<usize> {
        let line = usize::try_from(position["line"].as_u64()?).ok()?;
        let mut col = usize::try_from(position["character"].as_u64()?).ok()?;
        let mut offset = *self.0.get(line)?;
        for c in self.line(source, line)?.chars() {
            if col == 0 {
                break;
            }
            col = col.checked_sub(c.len_utf16())?;
            offset += c.len_utf8();
        }
        (col == 0).then_some(offset)
    }
}

// Edits in a notification refer to the result of preceding edits.
// Only a full replacement can restore synchronization after a bad range.
pub(super) fn change(old: Option<&str>, changes: &Value) -> Option<String> {
    let edits = changes.as_array()?.as_slice();
    if edits.is_empty() || edits.len() > 4096 {
        return None;
    }
    let mut draft = old.map(str::to_owned);
    for edit in edits {
        let text = edit["text"].as_str()?;
        if let Some(range) = edit.get("range") {
            let source = draft.as_mut()?;
            let map = Lines::new(source);
            let start = map.offset(source, &range["start"])?;
            let end = map.offset(source, &range["end"])?;
            let deleted = source.get(start..end)?;
            if edit
                .get("rangeLength")
                .is_some_and(|len| len.as_u64() != Some(deleted.encode_utf16().count() as u64))
                || source.len() - deleted.len() + text.len() > LIMIT
            {
                return None;
            }
            source.replace_range(start..end, text);
        } else if edit.get("rangeLength").is_none() && text.len() <= LIMIT {
            draft = Some(text.to_owned());
        } else {
            return None;
        }
    }
    draft
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utf16_roundtrip_and_atomic_changes() {
        let s = "𝔸 ≤ x\r\nℕ\n";
        let map = Lines::new(s);
        for offset in 0..=s.len() {
            if s.is_char_boundary(offset) && s.as_bytes().get(offset) != Some(&b'\n') {
                assert_eq!(
                    map.offset(s, &map.position(s, offset).unwrap()),
                    Some(offset)
                );
            }
        }
        let mut edits = json!([
            {"range":{"start":{"line":0,"character":0},"end":{"line":0,"character":2}},"text":"a","rangeLength":2},
            {"range":{"start":{"line":0,"character":5},"end":{"line":1,"character":1}},"text":"","rangeLength":3}
        ]);
        assert_eq!(change(Some(s), &edits).as_deref(), Some("a ≤ x\n"));
        assert_eq!(change(None, &edits), None);
        edits[1]["rangeLength"] = json!(2);
        assert_eq!(change(Some(s), &edits), None);
        edits[0]["range"]["end"]["character"] = json!(1);
        edits[0]["rangeLength"] = json!(1);
        assert_eq!(change(Some(s), &edits), None);
        assert!(map.offset(s, &json!({"line":0,"character":1})).is_none());
        assert!(map.position(s, s.find('\n').unwrap()).is_none());
        assert_eq!(
            map.position(s, s.len()),
            Some(json!({"line":2,"character":0}))
        );
    }

    #[test]
    fn logical_units_never_open_paths() {
        assert_eq!(
            unit("file:///a/%E2%84%95%20lemma.lath").as_deref(),
            Some("ℕ lemma.lath")
        );
        for bad in [
            "file:///a/%2Fetc",
            "file:///a/%2e%2e",
            "file:///a/%00",
            "file:///a/Bad.lean",
            "/a.lath",
            "file:///%FF",
        ] {
            assert!(unit(bad).is_none());
        }
    }
}
