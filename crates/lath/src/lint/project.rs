//! Project lint consumes only locked linker output. A linked declaration
//! reuses the paper verifier's exact source projection and its full closure.
use super::*;
use crate::{
    packages,
    paper::{claims, claims::projection::Declaration, Unit},
    Error,
};
use std::{
    collections::{hash_map::Entry, BTreeSet, VecDeque},
    path::Path,
};

fn stale() -> Error {
    Error::new(0, "package.changed: inconsistent lint inputs")
}

fn expired() -> Error {
    Error::new(0, "package.environment: the lint worker is no longer live")
}

/// Resolve and lint all selected files under the same package and environment
/// checks as a read-only build. The worker remains live through the last use.
pub fn project(
    worker: &mut Worker,
    root: &Path,
    unit: Option<&str>,
    receipt: &Value,
) -> Result<Value, Error> {
    let budget = settings(receipt).ok_or_else(stale)?;
    packages::with_manuscript(root, |mut linked, mut sources, _, executable| {
        if !worker.bound_to(executable) {
            return Err(expired());
        }
        for key in [
            "manifestSha256",
            "lockSha256",
            "environmentSha256",
            "revisions",
            "inputs",
        ] {
            if linked[key].is_null() || linked[key] != receipt[key] {
                return Err(stale());
            }
        }
        if let Some(n) = receipt["settings"]["budgetOverride"].as_u64() {
            linked["settings"]["budgetOverride"] = json!(n);
            linked["settings"]["budget"] = json!(n);
        }
        if receipt["settings"] != linked["settings"] {
            return Err(stale());
        }
        let mut selected = BTreeSet::new();
        let links = linked["modules"].as_array_mut().ok_or_else(stale)?;
        for row in links.iter().rev() {
            if unit.is_none_or(|path| row["path"] == path) || selected.contains(text(&row["name"]))
            {
                selected.insert(text(&row["name"]).to_owned());
                selected.extend(items(&row["imports"]).iter().map(|v| text(v).to_owned()));
            }
        }
        let mut units = Vec::new();
        for link in links.drain(..) {
            let name = text(&link["name"]).to_owned();
            if !selected.remove(&name) {
                continue;
            }
            let path = text(&link["path"]).to_owned();
            let (source, resolution) = sources.remove(&name).ok_or_else(stale)?;
            if receipt["revisions"][&path] != link["revision"]
                || link["revision"] != sha256(source.as_bytes())
            {
                return Err(stale());
            }
            units.push(Unit {
                name,
                path,
                source,
                resolution,
                link,
            });
        }
        if units.is_empty() || !selected.is_empty() {
            return Err(stale());
        }
        let result = if !units.iter().any(|u| {
            items(&u.resolution["mir"]["nodes"])
                .iter()
                .any(|n| n["kind"] == "module" || n["kind"] == "paper")
        }) {
            let mut reports = BTreeMap::new();
            for u in &units {
                reports.insert(u.path.clone(), lint(worker, &u.source, &u.path, receipt));
            }
            if reports.len() == 1 {
                reports.pop_first().unwrap().1
            } else {
                let mut issues = Vec::new();
                let mut checks = Vec::new();
                let mut exit = 0;
                for report in reports.values_mut() {
                    exit = exit.max(report["exitCode"].as_u64().ok_or_else(stale)?);
                    aggregate(report, &mut issues, &mut checks);
                }
                let mut result = summary(receipt, exit, issues, checks);
                result["files"] = json!(reports);
                result
            }
        } else {
            linked_checks(worker, &units, receipt, budget)?
        };
        if !worker.bound_to(executable) {
            return Err(expired());
        }
        Ok(result)
    })
}

fn summary(receipt: &Value, exit: u64, mut issues: Vec<Value>, checks: Vec<Value>) -> Value {
    sort(&mut issues);
    json!({"exitCode":exit,"verified":false,"state":match exit {0=>"checked",1=>"rejected",_=>"unavailable"},
        "diagnostics":issues,"lint":{"version":1,"levels":receipt["settings"]["advisories"],"extraChecks":checks}})
}

fn aggregate(report: &mut Value, issues: &mut Vec<Value>, checks: &mut Vec<Value>) {
    for row in items(&report["diagnostics"]) {
        let mut row = row.clone();
        if let Some(i) = row["evidence"]["check"].as_u64() {
            row["evidence"]["check"] = json!(i + checks.len() as u64);
        }
        issues.push(row);
    }
    checks.extend(items(&report["lint"]["extraChecks"]).iter().cloned());
}

// The paper audit reports every blocked member of the closure. A closure
// entry need not be a direct use. Search actual reference edges once per
// affected owner. Breadth first gives a shortest path, with the author's
// reference order breaking ties, including repeated uses of one target.
fn dependency_paths(
    declarations: &[Declaration<'_>],
    owner: usize,
    issues: &mut [Value],
) -> Result<(), Error> {
    if !issues.iter().any(|row| row["dependency"].is_string()) {
        return Ok(());
    }
    let mut parents = HashMap::new();
    let mut queue = VecDeque::from([owner]);
    while let Some(i) = queue.pop_front() {
        for &(location, j) in &declarations[i].uses {
            if let Entry::Vacant(slot) = parents.entry(declarations[j].id) {
                slot.insert((i, location, j));
                queue.push_back(j);
            }
        }
    }
    for row in issues {
        let Some(mut id) = row["dependency"].as_str() else {
            continue;
        };
        let mut path = vec![id];
        let mut locations = Vec::new();
        let first_use = loop {
            let &(previous, bounds, next) = parents.get(id).ok_or_else(stale)?;
            let destination = &declarations[next];
            locations.push(related(
                &destination.unit.path,
                destination.name_span,
                "Required declaration",
            ));
            id = declarations[previous].id;
            path.push(id);
            if previous == owner {
                break bounds;
            }
        };
        path.reverse();
        locations.reverse();
        let route = path.join(" → ");
        let problem = match text(&row["code"]) {
            "proof.incomplete_dependency" => "A required proof is unfinished",
            "proof.rejected_dependency" => "A required declaration was rejected",
            "axiom.unapproved" => "A required axiom lacks approval",
            _ => "Evidence for a required declaration is unavailable",
        };
        row["evidence"]["dependencyPath"] = json!(path);
        row["message"] = json!(format!("{problem}. The dependency path is {route}."));
        row["span"] = json!(first_use);
        row["related"] = Value::Array(locations);
    }
    Ok(())
}

fn linked_checks(
    worker: &mut Worker,
    units: &[Unit],
    receipt: &Value,
    budget: u16,
) -> Result<Value, Error> {
    let mut claims = claims::assess(Some(worker), units, &[], budget)?;
    let declarations = claims::projection::catalog(units, &[])?;
    let by_id: BTreeMap<_, _> = declarations.iter().map(|d| (d.id, d)).collect();
    let mut issues = Vec::new();
    let mut checks = Vec::new();
    let mut exit = 0;
    for (index, decl) in declarations.iter().enumerate() {
        let u = decl.unit;
        let claim = claims.get_mut(decl.id).ok_or_else(stale)?;
        let context = claim["projection"].take();
        let proof = &mut claim["proof"];
        if proof.is_object() {
            let source = text(&context["source"]);
            analyze(worker, source, receipt, proof);
            let origins = items(&context["origins"]);
            let (_, prior) = origins.split_last().ok_or_else(stale)?;
            let ranges = Locations::new(&declarations, index, source, origins)?;
            let mut projected = Vec::new();
            aggregate(proof, &mut projected, &mut checks);
            for mut row in projected {
                if ranges.locate(u, &mut row, prior, &by_id)? {
                    ranges.display(u, &mut row)?;
                    issues.push(row);
                }
            }
        }
        claim["projection"] = context;
        if claim["state"] != "verified" {
            exit = exit.max(if claim["state"] == "unavailable" {
                3
            } else {
                1
            });
            let start = issues.len();
            for original in items(&claim["diagnostics"]) {
                if original["location"] == "projection" {
                    continue;
                }
                let mut issue = original.clone();
                issue["file"] = json!(u.path);
                issue["revision"] = u.link["revision"].clone();
                if issue["span"].is_null() {
                    issue["span"] = claim["source"].clone();
                }
                issue["severity"] = json!("error");
                issue["category"] = json!(text(&issue["code"]).split('.').next());
                let id = decl.id;
                issue["message"] = json!(match text(&issue["code"]) {
                    "proof.hole" => format!("This goal in {id} still needs a proof."),
                    "proof.duplicate_hole" =>
                        format!("A proof hole in {id} repeats an existing name."),
                    "axiom.unapproved" => format!("The axiom {id} lacks approval."),
                    "paper.unsupported_projection" =>
                        format!("Cannot isolate {id} with its original dependencies."),
                    "paper.implicit_premise" =>
                        format!("The proof of {id} used a premise outside the original context."),
                    _ => format!("Complete checking evidence for {id} is unavailable."),
                });
                issue["related"] = json!([]);
                issue["suggestions"] = json!([]);
                issue["declaration"] = json!(decl.name);
                issue["evidence"] =
                    json!({"dependencyPath":[claim["id"]],"dependency":original["dependency"]});
                if let Some(hole) = items(&claim["holes"])
                    .iter()
                    .find(|h| h["span"] == original["span"])
                {
                    issue["evidence"] = hole.clone();
                    crate::service::diagnostics::describe(&u.resolution, &mut issue);
                }
                issues.push(issue);
            }
            dependency_paths(&declarations, index, &mut issues[start..])?;
            if issues.len() == start && items(&claim["diagnostics"]).is_empty() {
                issues.push(json!({"code":"proof.conjecture","file":u.path,"span":claim["source"],
                        "message":"This declaration lacks a complete proof.","severity":"error","category":"proof",
                        "related":[],"suggestions":[]}));
            }
        }
    }
    if issues.iter().any(|r| r["severity"] == "error") {
        exit = exit.max(1);
    }
    if issues.iter().any(|r| r["code"] == "lint.unavailable") {
        exit = 3;
    }
    let mut result = summary(receipt, exit, issues, checks);
    result["claims"] = json!(claims);
    Ok(result)
}

// An unconditional projection renames whole declaration labels and references.
// Map only unchanged byte runs and the endpoints of each complete name.
// An offset inside a generated alias cannot identify an authored character.
pub(crate) struct Locations<'a> {
    projected: Span,
    original: Span,
    boundaries: BTreeMap<usize, (usize, usize)>,
    names: HashMap<&'a str, Spelling<'a>>,
}

struct Spelling<'a> {
    qualified: &'a str,
    uses: Vec<(Span, &'a str)>,
}

impl<'a> Locations<'a> {
    pub(crate) fn new(
        declarations: &'a [Declaration<'a>],
        index: usize,
        source: &str,
        origins: &'a [Value],
    ) -> Result<Self, Error> {
        let target = declarations.get(index).ok_or_else(stale)?;
        let original = target.source;
        let u = target.unit;
        if origins.len() != target.closure.len() + 1 {
            return Err(stale());
        }
        let mut names = HashMap::new();
        let mut cursor = 0;
        for (&i, origin) in target.closure.iter().chain([&index]).zip(origins) {
            let d = declarations.get(i).ok_or_else(stale)?;
            let name = origin["name"].as_str().ok_or_else(stale)?;
            let [start, end] = span(&origin["projected"]).ok_or_else(stale)?;
            let [a, b] = d.name_span;
            let body = source.get(start..end).ok_or_else(stale)?;
            let offset = a.checked_sub(d.source[0]).ok_or_else(stale)?;
            if origin["id"] != d.id
                || origin["path"] != d.unit.path
                || origin["revision"] != d.unit.link["revision"]
                || origin["source"] != json!(d.source)
                || origin["assumptions"] != json!([])
                || start != cursor
                || source.as_bytes().get(end) != Some(&b'\n')
                || !contains(d.source, d.name_span)
                || d.unit.source.get(a..b) != Some(d.name)
                || body.get(..offset) != d.unit.source.get(d.source[0]..a)
                || name.is_empty()
                || name == d.name
                || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
                || body.get(offset..offset + name.len()) != Some(name)
                || body
                    .as_bytes()
                    .get(offset + name.len())
                    .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
            {
                return Err(stale());
            }
            let spelling = Spelling {
                qualified: d.id,
                uses: vec![],
            };
            if names.insert(name, spelling).is_some() {
                return Err(stale());
            }
            cursor = end + 1;
        }
        if cursor != source.len() {
            return Err(stale());
        }

        let projected = span(&origins.last().ok_or_else(stale)?["projected"]).ok_or_else(stale)?;
        let (mut a, mut b) = (original[0], projected[0]);
        let mut boundaries = BTreeMap::new();
        // The catalog has checked each occurrence against both the MIR and
        // the linker. Include the target label even if it has no dependencies.
        let edits = std::iter::once((target.name_span, index)).chain(target.uses.iter().copied());
        for (range, expected) in edits {
            let end = b
                .checked_add(range[0].checked_sub(a).ok_or_else(stale)?)
                .ok_or_else(stale)?;
            if !contains(original, range) || source.get(b..end) != u.source.get(a..range[0]) {
                return Err(stale());
            }
            boundaries.insert(b, (a, end));
            let length = source
                .get(end..projected[1])
                .ok_or_else(stale)?
                .bytes()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == b'_')
                .count();
            b = end + length;
            a = range[1];
            let alias = source.get(end..b).ok_or_else(stale)?;
            let spelling = names.get_mut(alias).ok_or_else(stale)?;
            if declarations.get(expected).ok_or_else(stale)?.id != spelling.qualified {
                return Err(stale());
            }
            let written = u.source.get(range[0]..range[1]).ok_or_else(stale)?;
            spelling.uses.push((range, written));
        }
        if source.get(b..projected[1]) != u.source.get(a..original[1]) {
            return Err(stale());
        }
        boundaries.insert(b, (a, projected[1]));
        Ok(Self {
            projected,
            original,
            boundaries,
            names,
        })
    }

    // Replace complete display identifiers only. An alias ending in 1 must
    // never change the prefix of one ending in 10. Prefer the exact cited
    // occurrence when both short and qualified spellings occur in the proof.
    fn restore(&self, field: &mut Value, at: Span) -> bool {
        let Some(input) = field.as_str() else {
            return true;
        };
        let separator = |c: char| !c.is_ascii_alphanumeric() && c != '_';
        let mut available = true;
        let mut output = String::new();
        for fragment in input.split_inclusive(separator) {
            let word = fragment.trim_end_matches(separator);
            if let Some(name) = self.names.get(word) {
                let occurrence = name
                    .uses
                    .iter()
                    .find(|(s, _)| contains(at, *s))
                    .or_else(|| name.uses.first());
                if let Some((_, spelling)) = occurrence {
                    output.push_str(spelling);
                } else {
                    // A dependency of the cited proof may be out of scope
                    // here. Identify it in prose, but never propose it as code.
                    available = false;
                    output.push_str(name.qualified);
                }
                output.push_str(&fragment[word.len()..]);
            } else {
                output.push_str(fragment);
            }
        }
        *field = Value::String(output);
        available
    }

    pub(crate) fn display(&self, u: &Unit, row: &mut Value) -> Result<(), Error> {
        // The checked terms, premise IDs and projection remain in the proof
        // coordinate system. Only the author's display and edits use this map.
        let at = span(&row["span"]).ok_or_else(stale)?;
        if row["source"]["line"].is_u64() {
            let prefix = u.source.get(..at[0]).ok_or_else(stale)?;
            let start = prefix.rfind('\n').map_or(0, |i| i + 1);
            let line = prefix.matches('\n').count() + 1;
            let column = prefix[start..].chars().count() + 1;
            let body = u.source[start..].lines().next().unwrap_or_default();
            let snippet = body.split("--").next().unwrap_or_default().trim();
            row["source"] = json!({"line":line,"reasonColumn":column,"text":snippet});
        }
        if self.names.is_empty() {
            return Ok(());
        }
        for key in [
            "/declaration",
            "/declarationId",
            "/origin",
            "/message",
            "/expected",
            "/actual/reference",
            "/actual/type",
        ] {
            if let Some(field) = row.pointer_mut(key) {
                self.restore(field, at);
            }
        }
        let mut usable = true;
        if let Some(field) = row.pointer_mut("/suggestion/replaceStepWith") {
            usable = self.restore(field, at);
        }
        if let Some(edits) = row["suggestions"].as_array_mut() {
            for edit in edits {
                usable &= self.restore(&mut edit["text"], at);
            }
        }
        if !usable {
            row.as_object_mut().ok_or_else(stale)?.remove("suggestion");
            row["suggestions"] = json!([]);
        }
        Ok(())
    }

    pub(crate) fn locate(
        &self,
        u: &Unit,
        row: &mut Value,
        prior: &[Value],
        declarations: &BTreeMap<&str, &Declaration<'_>>,
    ) -> Result<bool, Error> {
        let Some(bounds) = span(&row["span"]) else {
            row["span"] = json!(self.original);
            row["file"] = json!(u.path);
            row["revision"] = u.link["revision"].clone();
            return Ok(true);
        };
        if !contains(self.projected, bounds) {
            return Ok(false);
        }
        let location = |pos: usize| {
            let (from, (to, limit)) = self
                .boundaries
                .range(..=pos)
                .next_back()
                .ok_or_else(stale)?;
            if pos > *limit {
                return Err(stale());
            }
            Ok(to + (pos - from))
        };
        let [a, b] = bounds;
        let (start, end) = (location(a)?, location(b)?);
        if u.source.get(start..end).is_none() || end > self.original[1] {
            return Err(stale());
        }
        row["span"] = json!([start, end]);
        row["revision"] = u.link["revision"].clone();
        if row.get("class").is_some() {
            if text(&row["text"]).starts_with("Lean ") {
                row["text"] = json!(format!("Lean {}", &u.source[start..end]));
            }
            return Ok(true);
        }
        row["file"] = json!(u.path);
        for group in ["related", "suggestions"] {
            if let Some(entries) = row.get_mut(group).and_then(Value::as_array_mut) {
                for entry in entries {
                    if self.locate(u, entry, prior, declarations)? {
                        continue;
                    }
                    // A cited closed proposition can be an earlier declaration
                    // in the projection. Its label belongs to its own source
                    // file. No edit may cross this boundary.
                    if group != "related" {
                        return Err(stale());
                    }
                    let at = span(&entry["span"]).ok_or_else(stale)?;
                    let origin = prior
                        .iter()
                        .find(|r| span(&r["projected"]).is_some_and(|s| contains(s, at)))
                        .ok_or_else(stale)?;
                    let target = declarations.get(text(&origin["id"])).ok_or_else(stale)?;
                    if origin["path"] != target.unit.path
                        || origin["revision"] != target.unit.link["revision"]
                        || span(&origin["source"]) != Some(target.source)
                    {
                        return Err(stale());
                    }
                    entry["file"] = json!(target.unit.path);
                    entry["span"] = json!(target.name_span);
                }
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> Vec<Unit> {
        let source = concat!(
            "lemma bound\n  show (0 : ℕ) < 0 + 1\nproof\n  by adding one\nend\n",
            "-- Keep the original label and the UTF-8 byte ranges.\n",
            "private lemma hidden\n  show (0 : ℕ) ≤ 0 + 1\nproof\n",
            "  calculation\n    (0 : ℕ) ≤ 0 + 1  by bound\nend\n"
        );
        let (link, resolution) = crate::modules::standalone(source).unwrap();
        vec![Unit {
            name: "Projection".into(),
            path: "Projection.lath".into(),
            source: source.into(),
            link,
            resolution,
        }]
    }

    fn projection(declarations: &[Declaration<'_>]) -> (String, Vec<Value>) {
        let mut source = String::new();
        let mut origins = vec![];
        for (d, name) in declarations
            .iter()
            .zip(["LathPaper0XDecl0", "LathPaper0XDecl1"])
        {
            let start = source.len();
            let [a, b] = d.source;
            let projected = d.unit.source[a..b]
                .replace("hidden", "LathPaper0XDecl1")
                .replace("bound", "LathPaper0XDecl0");
            source.push_str(&projected);
            origins.push(json!({
                "id":d.id,"name":name,"source":d.source,"path":d.unit.path,
                "revision":d.unit.link["revision"],"projected":[start,source.len()],
                "assumptions":[]
            }));
            source.push('\n');
        }
        (source, origins)
    }

    fn last(source: &str, text: &str) -> Span {
        let start = source.rfind(text).unwrap();
        [start, start + text.len()]
    }

    #[test]
    fn projected_names_in_diagnostics() {
        let units = fixture();
        let u = &units[0];
        let declarations = claims::projection::catalog(&units, &[]).unwrap();
        let (source, origins) = projection(&declarations);
        let prior = &origins[..1];
        let names = declarations.iter().map(|d| (d.id, d)).collect();
        let map = Locations::new(&declarations, 1, &source, &origins).unwrap();
        let label = last(&source, "LathPaper0XDecl1");
        let mut finding = json!({"span":label,"declaration":"LathPaper0XDecl1",
            "declarationId":"declaration:syntax/decl:LathPaper0XDecl1/0/0",
            "message":"Inspect LathPaper0XDecl1 and LathPaper0XDecl10."});
        assert!(map.locate(u, &mut finding, prior, &names).unwrap());
        map.display(u, &mut finding).unwrap();
        assert_eq!(finding["span"], json!(last(&u.source, "hidden")));
        assert_eq!(finding["declaration"], "hidden");
        assert_eq!(
            finding["declarationId"],
            "declaration:syntax/decl:hidden/0/0"
        );
        assert_eq!(finding["message"], "Inspect hidden and LathPaper0XDecl10.");

        let mut report = completion::inspect(&source, "Projection.hidden", 512);
        crate::service::diagnostics::locate(&mut report, &source);
        let mut issue = items(&report["diagnostics"])
            .iter()
            .find(|r| r["code"] == "proof.reason_type_mismatch")
            .unwrap()
            .clone();
        let receipt = json!({"settings":{"advisories":{}}});
        let doc = Document::new(&source, &report, &receipt);
        mandatory::explain(&doc, &mut issue);
        let evidence = issue["evidence"].clone();
        assert!(map.locate(u, &mut issue, prior, &names).unwrap());
        map.display(u, &mut issue).unwrap();
        assert_eq!(issue["file"], u.path);
        assert_eq!(issue["revision"], u.link["revision"]);
        assert_eq!(issue["declaration"], "hidden");
        assert!(!text(&issue["origin"]).contains("LathPaper"));
        assert_eq!(issue["span"], json!(last(&u.source, "bound")));
        assert_eq!(
            issue["related"][0]["span"],
            json!(declarations[0].name_span)
        );
        assert_eq!(issue["actual"]["reference"], "bound");
        assert_eq!(issue["suggestions"][0]["text"], "0 < 0 + 1  by bound");
        assert_eq!(
            issue["suggestions"][0]["span"],
            json!(last(&u.source, "(0 : ℕ) ≤ 0 + 1  by bound"))
        );
        assert_eq!(issue["evidence"], evidence);
        assert!(text(&issue["evidence"]["reference"]).contains("LathPaper0XDecl0"));
    }

    #[test]
    fn rejects_stale_origins() {
        let units = fixture();
        let declarations = claims::projection::catalog(&units, &[]).unwrap();
        let (source, origins) = projection(&declarations);
        for key in [
            "id",
            "source",
            "revision",
            "projected",
            "path",
            "name",
            "assumptions",
        ] {
            for index in 0..=1 {
                let mut changed = origins.clone();
                changed[index][key] = Value::Null;
                assert!(
                    Locations::new(&declarations, 1, &source, &changed).is_err(),
                    "{index} {key}"
                );
            }
        }
        for changed in [
            source.replace("LathPaper0XDecl1", "LathPaper0XDecl2"),
            source.replace("by LathPaper0XDecl0", "by LathPaper0XDecl1"),
            source.replace("0 + 1", "0 + 2"),
        ] {
            assert!(Locations::new(&declarations, 1, &changed, &origins).is_err());
        }
        let mut shifted = claims::projection::catalog(&units, &[]).unwrap();
        shifted[1].name_span[0] += 1;
        assert!(Locations::new(&shifted, 1, &source, &origins).is_err());
        let map = Locations::new(&declarations, 1, &source, &origins).unwrap();
        let [a, b] = last(&source, "LathPaper0XDecl1");
        let mut partial = json!({"span":[a+1,b]});
        assert!(map
            .locate(&units[0], &mut partial, &origins[..1], &BTreeMap::new())
            .is_err());
    }
}
