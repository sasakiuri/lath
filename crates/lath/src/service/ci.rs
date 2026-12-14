//! Read-only CI. The stage ledger is produced by the same service operations
//! as one-shot requests. No protocol field can submit or replace a verdict.
use super::{
    assess, format, lint, packages, select::items, sha256, testing, Call, Fault, Params, Session,
};
use serde_json::{json, Value};
use std::{path::Path, sync::atomic::Ordering};

const STAGES: [&str; 8] = [
    "dependencies",
    "formatting",
    "lint",
    "compilation",
    "verification",
    "tests",
    "axioms",
    "obligations",
];
const PROOF: [&str; 4] = ["compilation", "verification", "axioms", "obligations"];

fn missing() -> Fault {
    Fault::unavailable("ci.incomplete", "Missing or inconsistent stage evidence")
}

pub(super) fn active(call: &Call) -> Result<(), Fault> {
    if call
        .interrupts
        .as_ref()
        .is_some_and(|g| g.flag().load(Ordering::Acquire))
    {
        Err(Fault::unavailable("ci.cancelled", "CI was cancelled"))
    } else {
        Ok(())
    }
}

fn revision(call: &Call) -> &Value {
    if call.unit.is_empty() {
        &call.receipt["snapshot"]
    } else {
        &call.receipt["revisions"][&call.unit]
    }
}

fn state(exit: u8) -> &'static str {
    match exit {
        0 => "passed",
        1 => "failed",
        2 => "invalid",
        _ => "unavailable",
    }
}

fn code(row: &Value) -> Result<u8, Fault> {
    row["exitCode"]
        .as_u64()
        .filter(|n| *n <= 3)
        .map(|n| n as u8)
        .ok_or_else(missing)
}

fn selected(call: &Call, summary: &Value) -> Result<(u8, Value), Fault> {
    let mut exit = 0;
    let mut issues = vec![];
    for name in PROOF {
        let stage = &summary[name];
        let status = code(stage)?;
        if !stage["diagnostics"].is_array()
            || stage["passed"] != (status == 0)
            || (status == 0 && items(&stage["declarations"]).is_empty())
            || stage["count"] != items(&stage["declarations"]).len()
        {
            return Err(missing());
        }
        if name == "compilation" || call.command != "check" {
            exit = exit.max(status);
            for d in items(&stage["diagnostics"]) {
                if !issues.contains(d) {
                    issues.push(d.clone());
                }
            }
        }
    }
    Ok((exit, Value::Array(issues)))
}

pub(super) fn evaluation(call: &Call, report: Value) -> Result<Value, Fault> {
    if report["receipt"] != call.receipt || report["unit"] != call.unit {
        return Err(missing());
    }
    let summary = assess::summary(&report)?;
    let (exit, issues) = selected(call, &summary)?;
    let mut out = json!({"revision":revision(call),"verified":call.command=="verify" && exit==0,
        "state":state(exit),"exitCode":exit,"diagnostics":issues,"summary":summary});
    out["assessment"] = report;
    Ok(out)
}

pub(super) fn classify_assessment(call: &Call, result: &Value) -> u8 {
    let Ok((exit, issues)) = selected(call, &result["summary"]) else {
        return 3;
    };
    if result["verified"] != (exit == 0 && call.command == "verify")
        || result["state"] != state(exit)
        || result["assessment"]["receipt"] != call.receipt
        || result["assessment"]["unit"] != call.unit
        || assess::summary(&result["assessment"]).ok().as_ref() != Some(&result["summary"])
        || result["revision"] != *revision(call)
        || result["diagnostics"] != issues
        || result["exitCode"] != exit
    {
        return 3;
    }
    exit
}

fn issue(fault: Fault) -> Value {
    json!({"code":fault.code,"message":fault.message,"span":fault.span,"severity":"error"})
}

struct Ledger<'a> {
    call: &'a Call,
    rows: Vec<Value>,
}

impl<'a> Ledger<'a> {
    fn new(call: &'a Call) -> Self {
        Self {
            call,
            rows: Vec::new(),
        }
    }
    fn add(&mut self, name: &str, exit: u8, issues: Value, evidence: Value) {
        self.rows.push(
            json!({"name":name,"snapshot":self.call.receipt["snapshot"],"state":state(exit),
             "exitCode":exit,"diagnostics":issues,"evidence":evidence}),
        );
    }
    fn fault(&mut self, name: &str, fault: Fault) {
        self.add(name, fault.exit, json!([issue(fault)]), Value::Null);
    }
    fn finish(mut self) -> Value {
        let mut issues = vec![];
        let mut exit = 0;
        for row in &self.rows {
            exit = exit.max(code(row).unwrap_or(3));
            for d in items(&row["diagnostics"]) {
                if !issues.contains(d) {
                    issues.push(d.clone());
                }
            }
        }
        if exit == 0 && self.rows.len() != STAGES.len() {
            exit = 3;
            issues.push(issue(missing()));
        }
        for name in STAGES {
            if !self.rows.iter().any(|r| r["name"] == name) {
                self.rows
                    .push(json!({"name":name,"snapshot":self.call.receipt["snapshot"],
                    "state":"blocked","exitCode":exit,"diagnostics":[],"evidence":null}));
            }
        }
        self.rows
            .sort_by_key(|r| STAGES.iter().position(|&n| r["name"] == n));
        json!({"revision":revision(self.call),"verified":false,"state":state(exit),"exitCode":exit,
               "diagnostics":issues,"stages":self.rows})
    }
}

pub(super) fn failure(call: &Call, fault: Fault) -> Value {
    let mut ledger = Ledger::new(call);
    ledger.fault("dependencies", fault);
    ledger.finish()
}

fn digest(value: &Value) -> bool {
    value.as_str().is_some_and(|s| {
        s.len() == 64
            && s.bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    })
}

fn complete(call: &Call, stages: &[Value]) -> bool {
    let receipt = &call.receipt;
    let at = |i: usize| &stages[i]["evidence"];
    let modules = &at(0)["modules"];
    if !digest(&receipt["snapshot"])
        || !digest(revision(call))
        || [
            "mode",
            "inputs",
            "manifestSha256",
            "lockSha256",
            "settingsSha256",
            "environmentSha256",
            "revisions",
        ]
        .iter()
        .any(|&k| at(0).get(k).is_none() || at(0)[k] != receipt[k])
        || modules.as_object().is_none_or(|m| {
            m.is_empty()
                || m.iter()
                    .any(|(k, d)| !digest(d) || *d != receipt["revisions"][k])
        })
        || at(1)["canonical"] != *modules
        || at(2)["revisions"] != receipt["revisions"]
        || at(2)["levels"] != receipt["settings"]["advisories"]
        || !at(2)["extraChecks"].is_u64()
        || !matches!(at(2)["state"].as_str(), Some("verified" | "checked"))
    {
        return false;
    }
    let declarations = items(&at(3)["declarations"]);
    let ids = || declarations.iter().map(|d| &d["id"]);
    if declarations.is_empty()
        || ids().any(|v| v.as_str().is_none_or(str::is_empty))
        || ids()
            .filter_map(Value::as_str)
            .collect::<std::collections::BTreeSet<_>>()
            .len()
            != declarations.len()
    {
        return false;
    }
    for i in [3, 4, 6, 7] {
        let stage = at(i);
        let rows = items(&stage["declarations"]);
        if stage["passed"] != true
            || stage["count"] != declarations.len()
            || !rows.iter().map(|d| &d["id"]).eq(ids())
            || !rows.iter().all(|d| match i {
                3 => d["compiled"] == true,
                4 => {
                    d["verified"] == true
                        && d["state"] == "verified"
                        && d["statementPreserved"] == true
                        && digest(&d["revision"])
                        && digest(&d["first"])
                        && digest(&d["second"])
                        && d["unit"].is_string()
                        && d["name"].is_string()
                }
                6 => {
                    d["audited"] == true
                        && d["axioms"].is_array()
                        && d["dependencies"].is_array()
                        && d["name"].is_string()
                        && (receipt["mode"] != "project"
                            || (d["premises"] == json!([])
                                && d["direct"].is_array()
                                && d["closure"].is_array()))
                }
                _ => {
                    d["complete"] == true
                        && d["open"] == json!([])
                        && d["checked"].is_u64()
                        && (receipt["mode"] != "project" || d["holes"] == json!([]))
                }
            })
        {
            return false;
        }
    }
    for (i, d) in declarations.iter().enumerate() {
        let verified = &at(4)["declarations"][i];
        if !digest(&d["codeSha256"])
            || !digest(&verified["coreSha256"])
            || verified["first"] != d["codeSha256"]
            || verified["second"] != d["codeSha256"]
            || verified["name"] != d["name"]
            || at(6)["declarations"][i]["name"] != d["name"]
            || d["revision"] != verified["revision"]
        {
            return false;
        }
    }
    let cases = items(&at(5)["cases"]);
    let mut seen = std::collections::BTreeSet::new();
    !cases.is_empty()
        && at(5)["count"] == cases.len()
        && (receipt["settings"]["testCases"].is_array() || cases.iter().map(|r| &r["id"]).eq(ids()))
        && cases.iter().all(|r| {
            r["id"]
                .as_str()
                .is_some_and(|id| !id.is_empty() && seen.insert(id))
                && r["class"].is_string()
                && r["file"].is_string()
                && r["status"] == "passed"
                && digest(&r["evidenceSha256"])
                && digest(&r["inputSha256"])
        })
}

pub(super) fn classify(call: &Call, result: &Value) -> u8 {
    let stages = items(&result["stages"]);
    if stages.len() != STAGES.len()
        || result["verified"] != false
        || result["revision"] != *revision(call)
        || !result["diagnostics"].is_array()
        || active(call).is_err()
    {
        return 3;
    }
    let mut exit = 0;
    for (name, row) in STAGES.iter().zip(stages) {
        let Ok(status) = code(row) else {
            return 3;
        };
        if row["name"] != *name
            || row["snapshot"] != call.receipt["snapshot"]
            || !row["diagnostics"].is_array()
            || (row["state"] != state(status) && !(status > 0 && row["state"] == "blocked"))
            || (status == 0
                && (row["evidence"].as_object().is_none_or(|m| m.is_empty())
                    || !row["snapshot"].is_string()
                    || items(&row["diagnostics"])
                        .iter()
                        .any(|r| r["severity"] == "error")))
        {
            return 3;
        }
        exit = exit.max(status);
    }
    if result["exitCode"] != exit
        || result["state"] != state(exit)
        || (exit == 0
            && (!complete(call, stages)
                || items(&result["diagnostics"])
                    .iter()
                    .any(|r| r["severity"] == "error")))
    {
        return 3;
    }
    exit
}

// No Lean context, case file, or module is selected by the CI request. Use
// the held project capture and compare the effective (possibly overridden)
// budget as well as every input hash before consulting its linked views.
type Sources = Vec<(String, String, Value)>;
fn inputs(call: &Call, root: Option<&Path>) -> Result<(Value, Sources), Fault> {
    let receipt = &call.receipt;
    let mut fields = receipt.clone();
    let snapshot = fields
        .as_object_mut()
        .and_then(|m| m.remove("snapshot"))
        .ok_or_else(missing)?;
    if snapshot != sha256(fields.to_string().as_bytes())
        || receipt["version"] != 1
        || !receipt["environmentSha256"].is_string()
        || receipt["settingsSha256"] != sha256(receipt["settings"].to_string().as_bytes())
    {
        return Err(missing());
    }
    let mut deps = json!({"mode":receipt["mode"],"revisions":receipt["revisions"],"inputs":receipt["inputs"],
        "manifestSha256":receipt["manifestSha256"],"lockSha256":receipt["lockSha256"],
        "settingsSha256":receipt["settingsSha256"],"environmentSha256":receipt["environmentSha256"]});
    let Some(root) = root else {
        if receipt["mode"] != "standalone"
            || receipt["revisions"][&call.unit] != sha256(call.source.as_bytes())
            || receipt["inputs"] != receipt["revisions"]
        {
            return Err(missing());
        }
        deps["modules"] = receipt["revisions"].clone();
        return Ok((
            deps,
            vec![(call.unit.clone(), call.source.clone(), Value::Null)],
        ));
    };
    packages::with_project(root, |linked, views, _, _, packages| {
        let fields = [
            "manifestSha256",
            "lockSha256",
            "environmentSha256",
            "revisions",
            "inputs",
        ];
        let mut settings = linked["settings"].clone();
        if let Some(n) = receipt["settings"]["budgetOverride"].as_u64() {
            settings["budgetOverride"] = json!(n);
            settings["budget"] = json!(n);
        }
        if linked["complete"] != true
            || receipt["mode"] != "project"
            || receipt["settings"] != settings
            || fields
                .iter()
                .any(|&k| linked[k].is_null() || linked[k] != receipt[k])
        {
            return Err(crate::Error::new(0, "package.changed: CI input mismatch"));
        }
        Ok(format::units(&linked["modules"], views).and_then(|units| {
            let mut revisions = json!({});
            let mut sources = Vec::new();
            for u in units {
                if revisions.get(&u.path).is_some() {
                    return Err(missing());
                }
                revisions[&u.path] = u.link["revision"].clone();
                sources.push((u.path, u.source, u.resolution));
            }
            // Identical packages reached by two diamond paths have one
            // linked representative. Check the physical copies above and
            // independently enumerate the exact representative sources here.
            let mut expected = json!({});
            for package in packages {
                for (local, source) in package.sources {
                    let path = if package.path.is_empty() {
                        local.clone()
                    } else {
                        format!("{}/{}", package.path, local)
                    };
                    if receipt["revisions"][&path] != sha256(source.as_bytes())
                        || expected.get(&path).is_some()
                    {
                        return Err(missing());
                    }
                    expected[&path] = receipt["revisions"][&path].clone();
                }
            }
            if revisions != expected {
                return Err(missing());
            }
            deps["modules"] = expected;
            Ok((deps, sources))
        }))
    })?
}

// Check mode only. Equality with a canonical second printing means that
// subsequent compilation and proof checks use the very same bytes.
fn formatting(sources: Sources) -> (u8, Value, Value) {
    let mut files = json!({});
    let mut issues = Vec::new();
    let mut exit = 0;
    for (path, source, resolution) in sources {
        let check = || -> Result<String, Fault> {
            let text = format::layout(&source)?;
            let graph = if resolution.is_null() {
                crate::mir::resolve(&source, &path)?
            } else {
                resolution
            };
            if !graph["mir"]["nodes"].is_array()
                || graph["mir"]["revision"] != sha256(source.as_bytes())
            {
                return Err(missing());
            }
            format::unambiguous(&graph["mir"])?;
            Ok(text)
        };
        match check() {
            Ok(text) => {
                files[&path] = json!(sha256(text.as_bytes()));
                if text != source {
                    exit = exit.max(1);
                    issues.push(
                        json!({"file":path,"code":"format.difference","severity":"error",
                        "message":"The manuscript differs from its canonical formatting"}),
                    );
                }
            }
            Err(fault) => {
                exit = exit.max(fault.exit);
                let mut row = issue(fault);
                row["file"] = json!(path);
                issues.push(row);
            }
        }
    }
    (exit, Value::Array(issues), json!({"canonical":files}))
}

fn review(call: &Call, raw: Value) -> Result<(u8, Value, Value), Fault> {
    let report = lint::review(raw, revision(call))?;
    let exit = code(&report)?;
    let check = &report["lint"];
    if check["version"] != 1
        || check["levels"] != call.receipt["settings"]["advisories"]
        || !check["extraChecks"].is_array()
        || (exit == 0
            && (items(&report["diagnostics"]).iter().any(|r| {
                !matches!(
                    r["severity"].as_str(),
                    Some("warning" | "information" | "info")
                )
            }) || !matches!(report["state"].as_str(), Some("verified" | "checked"))))
    {
        return Err(missing());
    }
    Ok((
        exit,
        report["diagnostics"].clone(),
        json!({"levels":check["levels"],"state":report["state"],
        "extraChecks":items(&check["extraChecks"]).len(),"revisions":call.receipt["revisions"]}),
    ))
}

fn test_evidence(call: &Call, report: Value, summary: &Value) -> Result<(u8, Value, Value), Fault> {
    let status = testing::classify(call, &report);
    if status != code(&report)? || report["revision"] != *revision(call) {
        return Err(missing());
    }
    let cases = items(&report["cases"]);
    if status == 0
        && !call.receipt["settings"]["testCases"].is_array()
        && !summary.is_null()
        && !cases
            .iter()
            .map(|r| &r["id"])
            .eq(items(&summary["compilation"]["declarations"])
                .iter()
                .map(|r| &r["id"]))
    {
        return Err(missing());
    }
    let observed = cases
        .iter()
        .map(|c| {
            json!({"id":c["id"],"file":c["file"],"class":c["class"],
        "status":c["status"],"inputSha256":c["inputSha256"],"evidenceSha256":c["evidenceSha256"]})
        })
        .collect::<Vec<_>>();
    Ok((
        status,
        report["diagnostics"].clone(),
        json!({"cases":observed,"count":report["count"]}),
    ))
}

impl Session {
    pub(super) fn ci(
        &mut self,
        call: &Call,
        p: &Params,
        root: Option<&Path>,
    ) -> Result<Value, Fault> {
        active(call)?;
        let mut ledger = Ledger::new(call);
        let (deps, sources) = inputs(call, root)?;
        ledger.add("dependencies", 0, json!([]), deps);
        active(call)?;
        let (exit, issues, files) = formatting(sources);
        ledger.add("formatting", exit, issues, files);
        active(call)?;
        let run = |this: &mut Session| this.observations(call, p, root, ledger);
        if let Some(guard) = &call.interrupts {
            let handle = self.worker()?.cancellation();
            super::repair::monitor(guard.flag(), handle, || run(self)).map_err(|e| {
                if e.code == "edit.cancelled" {
                    Fault::unavailable("ci.cancelled", "CI was cancelled")
                } else {
                    e
                }
            })
        } else {
            run(self)
        }
    }

    fn observations(
        &mut self,
        call: &Call,
        p: &Params,
        root: Option<&Path>,
        mut ledger: Ledger<'_>,
    ) -> Result<Value, Fault> {
        let raw = match root {
            Some(path) => {
                crate::lint::project(self.worker()?, path, None, &call.receipt).map_err(Fault::from)
            }
            None => Ok(crate::lint::lint(
                self.worker()?,
                &call.source,
                &call.unit,
                &call.receipt,
            )),
        };
        match raw.and_then(|report| review(call, report)) {
            Ok((exit, issues, evidence)) => ledger.add("lint", exit, issues, evidence),
            Err(fault) => ledger.fault("lint", fault),
        }
        active(call)?;
        let summary = match self.assessment(call, root).and_then(|report| {
            if report["receipt"] != call.receipt || report["unit"] != call.unit {
                return Err(missing());
            }
            assess::summary(&report)
        }) {
            Ok(summary) => {
                selected(call, &summary)?;
                for name in PROOF {
                    let stage = &summary[name];
                    ledger.add(name,code(stage)?,stage["diagnostics"].clone(),
                        json!({"declarations":stage["declarations"],"count":stage["count"],"passed":stage["passed"]}));
                }
                summary
            }
            Err(fault) => {
                ledger.fault("compilation", fault);
                Value::Null
            }
        };
        active(call)?;
        let result = match root {
            Some(path) => self.test_project(call, path),
            None => self.test_file(call, p, None),
        };
        match result.and_then(|tests| test_evidence(call, tests, &summary)) {
            Ok((exit, issues, evidence)) => ledger.add("tests", exit, issues, evidence),
            Err(fault) => ledger.fault("tests", fault),
        }
        active(call)?;
        let result = ledger.finish();
        if classify(call, &result) != code(&result)? {
            return Err(missing());
        }
        Ok(result)
    }
}

#[cfg(all(test, feature = "qualification"))]
mod tests {
    use super::*;

    /// Corrupt real successful evidence at the production publication boundary.
    /// There is deliberately no injection switch on the CLI or in the protocol.
    #[test]
    fn every_stage_is_mandatory() {
        let source = "lemma selfEqual\n  let n ∈ ℕ\n  show n = n\nproof\n  by reflexivity\nend\n";
        let call = Call {
            version: 2,
            command: "ci".into(),
            unit: "Main.lath".into(),
            source: source.into(),
            receipt: packages::memory(source, "Main.lath", None).unwrap(),
            ..Default::default()
        };
        let mut session = Session::default();
        let valid = session.ci(&call, &Params::default(), None).unwrap();
        assert_eq!(classify(&call, &valid), 0, "{valid}");
        let reject = |broken: Value| {
            let output = super::super::diagnostics::envelope(&call, Ok(broken));
            assert_ne!(output["exitCode"], 0);
            assert!(!items(&output["diagnostics"]).is_empty());
        };
        for (i, field) in [
            "environmentSha256",
            "canonical",
            "levels",
            "declarations",
            "declarations",
            "cases",
            "declarations",
            "declarations",
        ]
        .iter()
        .enumerate()
        {
            let mut partial = valid.clone();
            partial["stages"].as_array_mut().unwrap().remove(i);
            reject(partial);
            let mut absent = valid.clone();
            absent["stages"][i]["evidence"]
                .as_object_mut()
                .unwrap()
                .remove(*field)
                .unwrap();
            reject(absent);
            for (key, bad) in [
                ("snapshot", json!("0".repeat(64))),
                ("state", json!("skipped")),
                ("state", json!("blocked")),
                ("state", json!("cancelled")),
                ("exitCode", json!(1)),
                ("evidence", json!({})),
                ("evidence", Value::Null),
            ] {
                let mut broken = valid.clone();
                broken["stages"][i][key] = bad;
                reject(broken);
            }
            let mut failed = valid.clone();
            let evidence = &mut failed["stages"][i]["evidence"];
            match i {
                0 => evidence["lockSha256"] = json!("1".repeat(64)),
                1 => evidence["canonical"]["Main.lath"] = json!("2".repeat(64)),
                2 => evidence["state"] = json!("rejected"),
                3 => evidence["declarations"][0]["compiled"] = json!(false),
                4 => evidence["declarations"][0]["statementPreserved"] = json!(false),
                5 => evidence["cases"][0]["status"] = json!("failed"),
                6 => evidence["declarations"][0]["audited"] = json!(false),
                7 => evidence["declarations"][0]["open"] = json!(["?hole"]),
                _ => unreachable!(),
            }
            reject(failed);
            println!("CI {} rejected a negative verdict, incomplete inventory, absent field, stale, skipped, blocked, cancelled, failed and empty evidence",STAGES[i]);
        }
    }
}
