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
            let (origin, prior) = items(&context["origins"]).split_last().ok_or_else(stale)?;
            let ranges = Locations::new(u, source, origin, prior)?;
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

// The only changes to an unconditional target in a claim projection are
// renamings of complete references. Verify every intervening byte before
// mapping diagnostic endpoints back to the author's file.
struct Locations<'a> {
    projected: Span,
    original: Span,
    boundaries: BTreeMap<usize, usize>,
    names: HashMap<&'a str, Spelling<'a>>,
}

struct Spelling<'a> {
    qualified: &'a str,
    uses: Vec<(Span, &'a str)>,
}

impl<'a> Locations<'a> {
    fn new(u: &'a Unit, source: &str, origin: &Value, prior: &'a [Value]) -> Result<Self, Error> {
        let projected = span(&origin["projected"]).ok_or_else(stale)?;
        let original = span(&origin["source"]).ok_or_else(stale)?;
        let mut names = HashMap::new();
        for earlier in prior {
            let name = earlier["name"].as_str().ok_or_else(stale)?;
            let qualified = earlier["id"].as_str().ok_or_else(stale)?;
            names.insert(
                name,
                Spelling {
                    qualified,
                    uses: vec![],
                },
            );
        }
        let (mut a, mut b) = (original[0], projected[0]);
        let mut boundaries = BTreeMap::from([(b, a)]);
        for reference in items(&u.link["references"]) {
            let range = span(&reference["span"]).ok_or_else(stale)?;
            if !contains(original, range) {
                continue;
            }
            let end = b + range[0].checked_sub(a).ok_or_else(stale)?;
            if source.get(b..end) != u.source.get(a..range[0]) {
                return Err(stale());
            }
            let length = source
                .get(end..)
                .ok_or_else(stale)?
                .bytes()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == b'_')
                .count();
            if length == 0 {
                return Err(stale());
            }
            b = end + length;
            a = range[1];
            let alias = source.get(end..b).ok_or_else(stale)?;
            let spelling = names.get_mut(alias).ok_or_else(stale)?;
            if reference["target"] != spelling.qualified {
                return Err(stale());
            }
            spelling.uses.push((range, &u.source[range[0]..range[1]]));
            boundaries.insert(b, a);
        }
        if source.get(b..projected[1]) != u.source.get(a..original[1]) {
            return Err(stale());
        }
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

    fn display(&self, u: &Unit, row: &mut Value) -> Result<(), Error> {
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
        for key in ["/message", "/expected", "/actual/reference", "/actual/type"] {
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

    fn locate(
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
            let (from, to) = self
                .boundaries
                .range(..=pos)
                .next_back()
                .ok_or_else(stale)?;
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
