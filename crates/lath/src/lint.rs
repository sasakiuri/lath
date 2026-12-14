//! Read-only mathematical diagnostics. Advisory settings apply only to the
//! closed advisory catalog. Checker, linker and audit errors stay mandatory.
//! Every invocation starts from source and fresh evidence.
mod advice;
mod mandatory;
mod project;
mod proof;

use crate::{
    completion,
    settings::{sha256, ADVISORIES},
    worker::Worker,
};
pub use project::project;
pub(crate) use project::Locations;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};

type Span = [usize; 2];

fn items(v: &Value) -> &[Value] {
    v.as_array().map(Vec::as_slice).unwrap_or_default()
}

fn span(v: &Value) -> Option<Span> {
    Some([v[0].as_u64()? as usize, v[1].as_u64()? as usize])
}

fn text(v: &Value) -> &str {
    v.as_str().unwrap_or_default()
}

fn contains([a, b]: Span, [x, y]: Span) -> bool {
    a <= x && y <= b
}

fn related(unit: &str, bounds: Span, message: &str) -> Value {
    json!({"file":unit, "span":bounds, "message":message})
}

fn sort(rows: &mut [Value]) {
    rows.sort_by(|a, b| {
        text(&a["file"])
            .cmp(text(&b["file"]))
            .then_with(|| span(&a["span"]).cmp(&span(&b["span"])))
            .then_with(|| text(&a["code"]).cmp(text(&b["code"])))
    });
}

fn settings(receipt: &Value) -> Option<u16> {
    let mut fields = receipt.clone();
    let identity = fields.as_object_mut()?.remove("snapshot")?;
    if identity != sha256(fields.to_string().as_bytes()) || receipt["version"] != 1 {
        return None;
    }
    let config = &receipt["settings"];
    let levels = config["advisories"].as_object()?;
    if levels.len() != ADVISORIES.len()
        || !ADVISORIES
            .iter()
            .all(|&id| matches!(text(&config["advisories"][id]), "off" | "error" | "warning"))
        || receipt["settingsSha256"] != sha256(config.to_string().as_bytes())
        || receipt["snapshot"].as_str()?.is_empty()
    {
        return None;
    }
    u16::try_from(config["budget"].as_u64()?)
        .ok()
        .filter(|&v| v <= 4096)
}

/// Check a single document from the caller's snapshot. A warning promoted
/// to an error affects lint success, never the proof state of that document.
pub fn lint(worker: &mut Worker, source: &str, unit: &str, receipt: &Value) -> Value {
    let revision = sha256(source.as_bytes());
    let Some(budget) = settings(receipt).filter(|_| receipt["revisions"][unit] == revision) else {
        return json!({"state":"unavailable","verified":false,"exitCode":3,"revision":revision,
            "diagnostics":[{"code":"snapshot.incomplete","category":"snapshot","severity":"error",
                "file":unit,"span":null,"message":"Missing or stale source and settings",
                "related":[],"suggestions":[]}]});
    };
    let mut report = completion::verify(worker, source, unit, budget);
    analyze(worker, source, receipt, &mut report);
    report
}

fn analyze(worker: &mut Worker, source: &str, receipt: &Value, report: &mut Value) {
    crate::service::diagnostics::locate(report, source);
    let mut diagnostics = report["diagnostics"]
        .take()
        .as_array()
        .cloned()
        .unwrap_or_default();
    let doc = Document::new(source, report, receipt);
    for issue in &mut diagnostics {
        mandatory::explain(&doc, issue);
    }
    let mut checks = Vec::new();
    if doc.checked {
        proof::inspect(worker, &doc, &mut diagnostics, &mut checks);
    } else if diagnostics.is_empty() {
        let mut issue =
            json!({"code":"evidence.missing","message":"No complete proof evidence is available"});
        mandatory::explain(&doc, &mut issue);
        diagnostics.push(issue);
    }
    advice::collect(&doc, &mut diagnostics);
    sort(&mut diagnostics);
    let unavailable = report["state"] == "unavailable"
        || diagnostics
            .iter()
            .any(|d| matches!(text(&d["code"]), "evidence.missing" | "lint.unavailable"));
    let failed = diagnostics.iter().any(|d| d["severity"] == "error");
    let summary = json!({"version":1,"levels":doc.levels,"extraChecks":checks});
    report["lint"] = summary;
    report["diagnostics"] = Value::Array(diagnostics);
    report["exitCode"] = json!(if unavailable {
        3
    } else if failed {
        1
    } else {
        0
    });
    if unavailable {
        report["state"] = json!("unavailable");
        report["verified"] = json!(false);
    }
}

struct Document<'a> {
    source: &'a str,
    unit: &'a str,
    report: &'a Value,
    levels: &'a Value,
    checked: bool,
    nodes: HashMap<&'a str, &'a Value>,
    edges: HashMap<(&'a str, &'a str), Vec<&'a str>>,
    syntax: HashMap<&'a str, &'a Value>,
    owners: BTreeMap<usize, (usize, &'a Value)>,
}

impl<'a> Document<'a> {
    fn new(source: &'a str, report: &'a Value, receipt: &'a Value) -> Self {
        let mir = &report["resolution"]["mir"];
        let mut edges: HashMap<_, Vec<_>> = HashMap::new();
        for row in items(&mir["edges"]) {
            edges
                .entry((text(&row["from"]), text(&row["role"])))
                .or_default()
                .push(text(&row["to"]));
        }
        let syntax: HashMap<_, _> = items(&mir["syntax"])
            .iter()
            .map(|s| (text(&s["id"]), s))
            .collect();
        let mut nodes = HashMap::new();
        let mut owners = BTreeMap::new();
        for node in items(&mir["nodes"]) {
            nodes.insert(text(&node["id"]), node);
            if node["kind"] == "declaration" {
                if let Some([a, b]) = syntax
                    .get(text(&node["origin"]))
                    .and_then(|s| span(&s["span"]))
                {
                    owners.insert(a, (b, node));
                }
            }
        }
        Self {
            source,
            unit: text(&report["unit"]),
            report,
            levels: &receipt["settings"]["advisories"],
            checked: report["verified"] == true && report["completion"]["evidence"] == "checked",
            nodes,
            edges,
            syntax,
            owners,
        }
    }
    fn at(&self, id: &str) -> Span {
        span(&self.syntax[id]["span"]).unwrap()
    }
    fn range(&self, node: &Value) -> Span {
        self.at(text(&node["origin"]))
    }
    fn extract(&self, [a, b]: Span) -> &'a str {
        &self.source[a..b]
    }
    fn owner(&self, [a, b]: Span) -> Option<&'a Value> {
        let (_, (end, node)) = self.owners.range(..=a).next_back()?;
        (b <= *end).then_some(*node)
    }
    fn targets<'b>(&'b self, id: &'b str, role: &'b str) -> &'b [&'a str] {
        self.edges
            .get(&(id, role))
            .map(Vec::as_slice)
            .unwrap_or_default()
    }
    fn entries(&self) -> &'a [Value] {
        items(&self.report["completion"]["entries"])
    }
    fn budget(&self) -> u16 {
        self.report["completion"]["budget"].as_u64().unwrap() as u16
    }
    fn suggestion(&self, range: Span, wording: &str) -> Value {
        json!({"class":"review","revision":self.report["revision"],"span":range,
               "text":wording,"verified":false})
    }
    fn finding(&self, code: &str, range: Span, message: &str, evidence: Value) -> Value {
        let category = match code {
            "lint.notation" | "lint.mixed_notation" => "style",
            "lint.unused_variable"
            | "lint.unused_assumption"
            | "lint.duplicate_assumption"
            | "lint.vacuity" => "potential",
            _ => "readability",
        };
        let mut issue = json!({"code":code,"category":category,"severity":self.levels[code],"file":self.unit,
            "span":range,"message":message,"revision":self.report["revision"],"evidence":evidence,
            "related":[],"suggestions":[]});
        if let Some(d) = self.owner(range) {
            issue["declaration"] = d["name"].clone();
            issue["declarationId"] = d["id"].clone();
        }
        issue
    }
    fn add(&self, out: &mut Vec<Value>, issue: Value) {
        if issue["severity"] != "off" {
            out.push(issue);
        }
    }
}
