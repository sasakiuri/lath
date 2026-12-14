//! Project lint consumes only locked linker output. A linked declaration
//! reuses the paper verifier's exact source projection and its full closure.
use super::*;
use crate::{
    packages,
    paper::{claims, Unit},
    Error,
};
use std::{collections::BTreeSet, path::Path};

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

fn linked_checks(
    worker: &mut Worker,
    units: &[Unit],
    receipt: &Value,
    budget: u16,
) -> Result<Value, Error> {
    let mut claims = claims::assess(Some(worker), units, &[], budget)?;
    let mut issues = Vec::new();
    let mut checks = Vec::new();
    let mut exit = 0;
    for u in units {
        for decl in items(&u.link["declarations"]) {
            let claim = claims.get_mut(text(&decl["id"])).ok_or_else(stale)?;
            let context = claim["projection"].take();
            let proof = &mut claim["proof"];
            if proof.is_object() {
                let source = text(&context["source"]);
                analyze(worker, source, receipt, proof);
                let origin = items(&context["origins"]).last().ok_or_else(stale)?;
                let ranges = Locations::new(u, source, origin)?;
                let mut projected = Vec::new();
                aggregate(proof, &mut projected, &mut checks);
                for mut row in projected {
                    if ranges.locate(u, &mut row)? {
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
                    issue["message"] = issue["code"].clone();
                    issue["related"] = json!([]);
                    issue["suggestions"] = json!([]);
                    issue["declaration"] = decl["name"].clone();
                    issue["evidence"] =
                        json!({"dependencyPath":[claim["id"]],"dependency":original["dependency"]});
                    if let Some(hole) = items(&claim["holes"])
                        .iter()
                        .find(|h| h["span"] == original["span"])
                    {
                        issue["evidence"] = hole.clone();
                    }
                    issues.push(issue);
                }
                if issues.len() == start && items(&claim["diagnostics"]).is_empty() {
                    issues.push(json!({"code":"proof.conjecture","file":u.path,"span":claim["source"],
                        "message":"This declaration lacks a complete proof.","severity":"error","category":"proof",
                        "related":[],"suggestions":[]}));
                }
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
struct Locations {
    projected: Span,
    original: Span,
    boundaries: BTreeMap<usize, usize>,
}

impl Locations {
    fn new(u: &Unit, source: &str, origin: &Value) -> Result<Self, Error> {
        let projected = span(&origin["projected"]).ok_or_else(stale)?;
        let original = span(&origin["source"]).ok_or_else(stale)?;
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
            boundaries.insert(b, a);
        }
        if source.get(b..projected[1]) != u.source.get(a..original[1]) {
            return Err(stale());
        }
        Ok(Self {
            projected,
            original,
            boundaries,
        })
    }

    fn locate(&self, u: &Unit, row: &mut Value) -> Result<bool, Error> {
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
                    if !self.locate(u, entry)? {
                        return Err(stale());
                    }
                }
            }
        }
        Ok(true)
    }
}
