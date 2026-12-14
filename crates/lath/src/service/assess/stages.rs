//! Each stage carries the exact ordered declaration inventory, including
//! private declarations. A definition has no step obligations. A manuscript
//! without declarations cannot pass by vacuity.
use super::{array, budget, claims, items, missing, proof, require, sha256, text, Result, Unit};
use serde_json::{json, Value};
use std::collections::BTreeSet;

#[derive(Default)]
struct Stages {
    compilation: Vec<Value>,
    verification: Vec<Value>,
    axioms: Vec<Value>,
    obligations: Vec<Value>,
    exit: u8,
    local: u8,
}

impl Stages {
    fn push(
        &mut self,
        id: &str,
        name: &str,
        proof: &Value,
        status: &proof::Outcome,
        claim: &Value,
    ) {
        let verified = status.verified;
        self.exit = self.exit.max(status.exit);
        if !status.compiled {
            self.local = self.local.max(status.exit.max(1));
        }
        let code = proof["emission"]["code"]
            .as_str()
            .map(|s| sha256(s.as_bytes()));
        let core = items(&proof["first"]["result"]["declarations"])
            .iter()
            .find(|entry| entry["name"] == name)
            .map(|entry| sha256(entry.to_string().as_bytes()));
        self.compilation
            .push(json!({"id":id,"name":name,"compiled":status.compiled,
            "revision":proof["revision"],"codeSha256":code}));
        let check = &proof["audit"]["comparison"];
        self.verification.push(json!({"id":id,"verified":verified,
            "state":if claim.is_null(){&proof["state"]}else{&claim["state"]},
            "unit":proof["unit"],"revision":proof["revision"],"name":name,
            "statementPreserved":check["corresponds"],"first":check["first"],"second":check["second"],"coreSha256":core}));
        let inventory = &proof["audit"]["inventories"]["first"][name];
        self.axioms
            .push(json!({"id":id,"name":name,"audited":verified,
            "dependencies":inventory["dependencies"],"axioms":inventory["axioms"],
            "direct":claim["dependencies"],"closure":claim["closure"],"premises":claim["axioms"]}));
        let mut checked = 0;
        let mut open = vec![];
        for row in items(&proof["completion"]["entries"])
            .iter()
            .filter(|row| row["declaration"] == name)
        {
            if verified && row["status"] == "checked" {
                checked += 1;
            } else {
                open.push(row);
            }
        }
        self.obligations.push(
            json!({"id":id,"complete":verified,"checked":checked,"open":open,
            "holes":claim["holes"]}),
        );
    }

    fn finish(self, report: &Value) -> Result<Value> {
        let count = self.compilation.len();
        let issues = array(&report["diagnostics"])?;
        let exit = if count == 0 {
            self.exit.max(1)
        } else {
            self.exit
        };
        let local = if count == 0 {
            self.local.max(1)
        } else {
            self.local
        };
        require(report["verified"] == (exit == 0) && (exit == 0) == issues.is_empty())?;
        let stage = |rows: Vec<Value>, code: u8| {
            let mut result = json!({"passed":code==0,"exitCode":code,"count":count,
                "diagnostics":if code==0 {&[][..]}else{issues}});
            result["declarations"] = Value::Array(rows);
            result
        };
        let mut summary = json!({});
        summary["compilation"] = stage(self.compilation, local);
        summary["verification"] = stage(self.verification, exit);
        summary["axioms"] = stage(self.axioms, exit);
        summary["obligations"] = stage(self.obligations, exit);
        Ok(summary)
    }
}

pub(super) fn review(report: &Value) -> Result<Value> {
    let receipt = &report["receipt"];
    let work = budget(receipt)?;
    let unit = report["unit"].as_str().ok_or_else(missing)?;
    let revision = if unit.is_empty() {
        &receipt["snapshot"]
    } else {
        &receipt["revisions"][unit]
    };
    require(
        report["version"] == 1
            && report["mode"] == receipt["mode"]
            && report["snapshot"] == receipt["snapshot"]
            && report["budget"] == work
            && report["unitsSha256"] == sha256(report["units"].to_string().as_bytes())
            && revision.is_string()
            && report["revision"] == *revision,
    )?;
    let sources = array(&report["units"])?;
    let mut stages = Stages::default();
    match text(&report["mode"])? {
        "standalone" => {
            let [file] = sources else {
                return Err(missing());
            };
            let source = file["source"].as_str().ok_or_else(missing)?;
            require(
                !unit.is_empty()
                    && file["name"] == unit
                    && file["path"] == unit
                    && *revision == sha256(source.as_bytes())
                    && report["claims"] == json!({}),
            )?;
            let doc = &report["document"];
            let status = proof::inspect(doc, source, unit, work)?;
            stages.exit = status.exit;
            for decl in items(&doc["resolution"]["declarations"]) {
                let name = text(&decl["name"])?;
                stages.push(name, name, doc, &status, &Value::Null);
            }
        }
        "project" => {
            require(!sources.is_empty() && report.get("document") == Some(&Value::Null))?;
            let mut paths = BTreeSet::new();
            let mut units = vec![];
            for row in sources {
                let path = text(&row["path"])?;
                let source = row["source"].as_str().ok_or_else(missing)?;
                require(
                    paths.insert(path) && receipt["revisions"][path] == sha256(source.as_bytes()),
                )?;
                units.push(Unit {
                    name: text(&row["name"])?.to_owned(),
                    path: path.to_owned(),
                    source: source.to_owned(),
                    resolution: row["resolution"].clone(),
                    link: row["link"].clone(),
                });
            }
            let reports = report["claims"].as_object().ok_or_else(missing)?;
            let catalog = claims::projection::catalog(&units, &[]).map_err(|_| missing())?;
            require(catalog.len() == reports.len())?;
            let prefix = (0..128)
                .map(|n| format!("LathPaper{n}X"))
                .find(|p| units.iter().all(|u| !u.source.contains(p)))
                .ok_or_else(missing)?;
            for (index, d) in catalog.iter().enumerate() {
                let row = reports.get(d.id).ok_or_else(missing)?;
                require(
                    row["id"] == d.id
                        && row["name"] == d.name
                        && row["form"] == d.form
                        && row["path"] == d.unit.path
                        && row["unit"] == d.unit.name
                        && row["source"] == json!(d.source)
                        && row["revision"] == d.unit.link["revision"]
                        && row["dependencies"] == d.row["dependencies"]
                        && row["closure"] == d.row["closure"]
                        && row["axioms"].is_array()
                        && row["holes"].is_array()
                        && row["diagnostics"].is_array()
                        && row["verified"].is_boolean(),
                )?;
                let verified = row["verified"] == true;
                require(verified == (row["state"] == "verified"))?;
                let proof = &row["proof"];
                if proof.is_null() {
                    require(
                        !verified
                            && row.get("projection") == Some(&Value::Null)
                            && matches!(
                                text(&row["state"])?,
                                "axiom" | "conjecture" | "rejected" | "incomplete" | "unavailable"
                            ),
                    )?;
                    let exit = if row["state"] == "unavailable" { 3 } else { 1 };
                    stages.push(
                        d.id,
                        d.name,
                        proof,
                        &proof::Outcome {
                            compiled: false,
                            verified: false,
                            exit,
                        },
                        row,
                    );
                    continue;
                }
                let projection =
                    claims::projection::build(&catalog, index, &prefix).ok_or_else(missing)?;
                require(
                    row["projection"]["source"] == projection.source
                        && array(&row["projection"]["origins"])? == projection.origins,
                )?;
                let target = projection.origins.last().ok_or_else(missing)?;
                let name = text(&target["name"])?;
                require(target["id"] == d.id)?;
                let mut status = proof::inspect(proof, &projection.source, d.id, work)?;
                if verified {
                    require(
                        status.verified
                            && !matches!(d.form, "axiom" | "conjecture")
                            && row["holes"] == json!([])
                            && row["axioms"] == json!([])
                            && row["diagnostics"] == json!([])
                            && d.closure
                                .iter()
                                .all(|&i| report["claims"][catalog[i].id]["verified"] == true)
                            && array(&proof["emission"]["names"])?
                                .iter()
                                .eq(projection.origins.iter().map(|r| &r["name"])),
                    )?;
                } else if row["state"] == "unavailable" {
                    status.exit = 3;
                    status.verified = false;
                } else {
                    require(!status.verified)?;
                }
                stages.push(d.id, name, proof, &status, row);
            }
        }
        _ => return Err(missing()),
    }
    stages.finish(report)
}
