//! Declaration transport between a package graph and a standalone manuscript.
//! Only complete names with matching linker and MIR evidence may be replaced.

use super::{failure, invalid, Result};
use crate::{
    modules::{self, Linked, Package},
    paper::{
        self,
        claims::projection::{catalog, Declaration},
        Unit,
    },
    settings::sha256,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;

const LIMIT: usize = 4 * 1024 * 1024;
pub(super) type Files = BTreeMap<String, String>;

pub(crate) struct Manuscript {
    units: Vec<Unit>,
    aliases: Vec<String>,
    pub projection: String,
    pub metadata: Value,
}

pub(crate) struct Restored {
    pub files: Files,
    pub modules: Value,
    pub projection: String,
}

fn assemble(links: &Value, mut views: Linked) -> Result<Vec<Unit>> {
    let mut units = Vec::new();
    for link in links.as_array().ok_or_else(invalid)? {
        let name = link["name"].as_str().ok_or_else(invalid)?.to_owned();
        let path = link["path"].as_str().ok_or_else(invalid)?.to_owned();
        let (source, resolution) = views.remove(&name).ok_or_else(invalid)?;
        if resolution["mir"]["revision"] != link["revision"]
            || sha256(source.as_bytes()) != link["revision"]
        {
            return Err(failure("stale", &path));
        }
        units.push(Unit {
            name,
            path,
            source,
            resolution,
            link: link.clone(),
        });
    }
    if !views.is_empty() || units.is_empty() {
        return Err(invalid());
    }
    Ok(units)
}

fn isolated(source: &str) -> Result<Unit> {
    let (link, resolution) = modules::standalone(source)?;
    Ok(Unit {
        name: "Projection".into(),
        path: "Projection.lath".into(),
        link,
        resolution,
        source: source.to_owned(),
    })
}

fn aliases(units: &[Unit], count: usize) -> Result<Vec<String>> {
    let prefix = (0..128)
        .map(|i| {
            if i == 0 {
                "LathProject".into()
            } else {
                format!("LathProject{i}X")
            }
        })
        .find(|p| units.iter().all(|u| !u.source.contains(p)))
        .ok_or_else(|| failure("capture", "no unused transport prefix"))?;
    Ok((0..count).map(|i| format!("{prefix}{i}")).collect())
}

fn append(out: &mut String, piece: &str) -> Result<()> {
    if out.len().saturating_add(piece.len()) > LIMIT {
        return Err(failure("limit", "standalone manuscript"));
    }
    out.push_str(piece);
    Ok(())
}

fn slice(source: &str, start: usize, end: usize) -> Result<&str> {
    source.get(start..end).ok_or_else(invalid)
}

// Never rewrite comments, binders or similarly spelled local names.
fn after_name<'a>(
    d: &Declaration<'_>,
    out: &mut String,
    mut replacement: impl FnMut(usize) -> Result<&'a str>,
) -> Result<()> {
    let mut cursor = d.name_span[1];
    for &([a, b], target) in &d.uses {
        append(out, slice(&d.unit.source, cursor, a)?)?;
        append(out, replacement(target)?)?;
        cursor = b;
    }
    append(out, slice(&d.unit.source, cursor, d.source[1])?)
}

fn project(declarations: &[Declaration<'_>], aliases: &[String]) -> Result<String> {
    if declarations.is_empty() || aliases.len() != declarations.len() {
        return Err(failure(
            "inventory",
            "empty or incomplete declaration sequence",
        ));
    }
    let mut source = String::new();
    for (d, alias) in declarations.iter().zip(aliases) {
        // Access and publication are module properties. The intermediate
        // program is private to this comparison and never an import scope.
        let keyword = match d.form {
            "definition" => "define",
            "lemma" | "theorem" => d.form,
            "axiom" => return Err(failure("axiom", d.id)),
            "conjecture" => return Err(failure("conjecture", d.id)),
            _ => return Err(invalid()),
        };
        append(&mut source, &format!("{keyword} {alias}"))?;
        after_name(d, &mut source, |target| {
            aliases.get(target).map(String::as_str).ok_or_else(invalid)
        })?;
        append(&mut source, "\n")?;
    }
    Ok(source)
}

fn bindings(
    original: &[Declaration<'_>],
    standalone: &[Declaration<'_>],
    aliases: &[String],
) -> Result<()> {
    if original.len() != standalone.len() || original.len() != aliases.len() {
        return Err(failure("inventory", "declaration count"));
    }
    for ((d, other), alias) in original.iter().zip(standalone).zip(aliases) {
        if other.name != alias
            || (d.form == "definition") != (other.form == "definition")
            || !matches!(other.form, "definition" | "theorem" | "lemma")
            || other.row["visibility"] != "public"
            || d.direct != other.direct
            || d.closure != other.closure
        {
            return Err(failure("binding", d.id));
        }
    }
    Ok(())
}

// Every requested file has a place in the archive, even a prose-only
// module. Store the exact gaps around declarations, never generated proof
// text as a substitute for the checked reverse translation.
fn layout(units: &[Unit], declarations: &[Declaration<'_>], aliases: &[String]) -> Result<Value> {
    let mut result = Vec::new();
    let mut i = 0;
    for unit in units {
        let mut module = unit.link.clone();
        let mut paper = Vec::new();
        let mut cursor = 0;
        for row in module["declarations"].as_array_mut().ok_or_else(invalid)? {
            let d = declarations.get(i).ok_or_else(invalid)?;
            if row["id"] != d.id || d.unit.name != unit.name {
                return Err(invalid());
            }
            paper.push(slice(&unit.source, cursor, d.source[0])?);
            row["alias"] = json!(aliases.get(i).ok_or_else(invalid)?);
            cursor = d.source[1];
            i += 1;
        }
        paper.push(slice(&unit.source, cursor, unit.source.len())?);
        module["paper"] = json!(paper);
        result.push(module);
    }
    if i != declarations.len() {
        return Err(invalid());
    }
    Ok(Value::Array(result))
}

fn restore_files(
    modules: &Value,
    original: &[Declaration<'_>],
    recovered: &[Declaration<'_>],
) -> Result<Files> {
    let mut files = Files::new();
    let mut i = 0;
    for module in modules.as_array().ok_or_else(invalid)? {
        let path = module["path"].as_str().ok_or_else(invalid)?;
        let mut text = String::new();
        for (slot, row) in module["declarations"]
            .as_array()
            .ok_or_else(invalid)?
            .iter()
            .enumerate()
        {
            let d = original.get(i).ok_or_else(invalid)?;
            let imported = recovered.get(i).ok_or_else(invalid)?;
            if row["id"] != d.id || row["alias"] != imported.name {
                return Err(invalid());
            }
            append(
                &mut text,
                module["paper"][slot].as_str().ok_or_else(invalid)?,
            )?;
            // Keep source visibility, the original declaration keyword and
            // the local label. All statements and bodies come from Lean.
            append(
                &mut text,
                slice(&d.unit.source, d.source[0], d.name_span[1])?,
            )?;
            let mut spellings = BTreeMap::new();
            for &([a, b], target) in &d.uses {
                spellings
                    .entry(target)
                    .or_insert(slice(&d.unit.source, a, b)?);
            }
            after_name(imported, &mut text, |target| {
                spellings.get(&target).copied().ok_or_else(invalid)
            })?;
            i += 1;
        }
        let last = module["paper"]
            .as_array()
            .and_then(|a| a.last())
            .and_then(Value::as_str)
            .ok_or_else(invalid)?;
        append(&mut text, last)?;
        if files.insert(path.to_owned(), text).is_some() {
            return Err(invalid());
        }
    }
    if i != original.len() {
        return Err(invalid());
    }
    Ok(files)
}

fn relink(receipt: &Value, packages: &[Package<'_>], files: &Files) -> Result<Vec<Unit>> {
    let mut replacements = Vec::new();
    for package in packages {
        let mut sources = BTreeMap::new();
        for local in package.sources.keys() {
            let path = if package.path.is_empty() {
                local.to_owned()
            } else {
                format!("{}/{local}", package.path)
            };
            let source = files.get(&path).ok_or_else(invalid)?;
            sources.insert(local.to_owned(), source.to_owned());
        }
        replacements.push(sources);
    }
    let restored = packages
        .iter()
        .zip(&replacements)
        .map(|(p, sources)| Package {
            path: p.path,
            sources,
            settings: p.settings,
        })
        .collect::<Vec<_>>();
    let mut views = Linked::new();
    let result = modules::link_retaining(
        &restored,
        receipt["manifestSha256"].as_str(),
        Some(&mut views),
    )?;
    assemble(&result["modules"], views)
}

fn same(left: &Value, right: &Value, keys: &[&str], id: &str) -> Result<()> {
    for &key in keys {
        if left.get(key).is_none() || left[key] != right[key] {
            return Err(failure("mismatch", &format!("{id}.{key}")));
        }
    }
    Ok(())
}

pub(crate) fn compare_layout(left: &Value, right: &Value) -> Result<()> {
    let (a, b) = (
        left.as_array().ok_or_else(invalid)?,
        right.as_array().ok_or_else(invalid)?,
    );
    if a.len() != b.len() {
        return Err(failure("inventory", "module count"));
    }
    for (source, recovered) in a.iter().zip(b) {
        let name = source["name"].as_str().ok_or_else(invalid)?;
        same(
            source,
            recovered,
            &["name", "path", "exports", "imports", "paper"],
            name,
        )?;
        let rows = source["declarations"].as_array().ok_or_else(invalid)?;
        let other = recovered["declarations"].as_array().ok_or_else(invalid)?;
        if rows.len() != other.len() {
            return Err(failure("inventory", name));
        }
        for (d, e) in rows.iter().zip(other) {
            same(
                d,
                e,
                &[
                    "id",
                    "alias",
                    "name",
                    "form",
                    "visibility",
                    "exported",
                    "type",
                    "dependencies",
                    "closure",
                ],
                d["id"].as_str().ok_or_else(invalid)?,
            )?;
        }
    }
    Ok(())
}

impl Manuscript {
    pub fn new(receipt: &Value, views: Linked, book: Option<&[u8]>) -> Result<Self> {
        let units = assemble(&receipt["modules"], views)?;
        for unit in &units {
            if receipt["revisions"][&unit.path] != unit.link["revision"] {
                return Err(failure("stale", &unit.path));
            }
        }
        paper::check_project(receipt, &units, book)?;
        let declarations = catalog(&units, &[])?;
        let aliases = aliases(&units, declarations.len())?;
        let projection = project(&declarations, &aliases)?;
        let isolated = isolated(&projection)?;
        bindings(&declarations, &catalog(&[isolated], &[])?, &aliases)?;
        let modules = layout(&units, &declarations, &aliases)?;
        let metadata = json!({"format":"lath.project","version":1,"snapshot":receipt["snapshot"],
            "lockSha256":receipt["lockSha256"],"modules":modules});
        Ok(Self {
            units,
            aliases,
            projection,
            metadata,
        })
    }

    pub fn restore(
        &self,
        receipt: &Value,
        packages: &[Package<'_>],
        book: Option<&[u8]>,
        source: &str,
    ) -> Result<Restored> {
        let original = catalog(&self.units, &[])?;
        let unit = [isolated(source)?];
        let recovered = catalog(&unit, &[])?;
        bindings(&original, &recovered, &self.aliases)?;
        let files = restore_files(&self.metadata["modules"], &original, &recovered)?;
        let units = relink(receipt, packages, &files)?;
        paper::check_project(receipt, &units, book)?;
        let declarations = catalog(&units, &[])?;
        let view = layout(&units, &declarations, &self.aliases)?;
        compare_layout(&self.metadata["modules"], &view)?;
        let projection = project(&declarations, &self.aliases)?;
        let modules = Value::Array(units.into_iter().map(|u| u.link).collect());
        Ok(Restored {
            files,
            modules,
            projection,
        })
    }
}
