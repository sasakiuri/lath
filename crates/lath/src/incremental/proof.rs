//! Cache only evidence produced by this session's verifier. Fingerprints
//! presented to the caller omit transport IDs and timers. The private seal
//! covers all bytes, including those volatile fields.

use super::digest;
use crate::{closure, evidence, settings::sha256};
use serde_json::{json, Value};
use std::io::{self, Write};

pub(super) const EVIDENCE_LIMIT: usize = 128 * 1024 * 1024;

struct Remaining(usize);

impl Write for Remaining {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0 = self
            .0
            .checked_sub(bytes.len())
            .ok_or_else(|| io::Error::other("evidence limit"))?;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

// Count compact document JSON without making another copy. Charge the
// maximum decimal width for each transport counter so retries and cache hits
// have the same cost even when their wire IDs or elapsed times differ.
pub(super) fn remaining(row: &Value, limit: usize) -> Option<usize> {
    let mut bytes = Remaining(limit);
    serde_json::to_writer(&mut bytes, row).ok()?;
    let report = &row["report"];
    for record in [
        &report["baseline"]["original"],
        &report["baseline"]["resolved"],
        &report["first"],
        &report["second"],
    ] {
        if record.is_null() {
            continue;
        }
        let times = record["result"]["timingsNs"]
            .as_object()
            .into_iter()
            .flat_map(|m| m.values());
        for counter in std::iter::once(&record["request"]["id"]).chain(times) {
            let digits = counter.as_u64()?.checked_ilog10().unwrap_or(0) + 1;
            bytes.0 = bytes.0.checked_sub((20 - digits) as usize)?;
        }
    }
    Some(bytes.0)
}

pub(super) struct Entry {
    input: String,
    seal: String,
    row: Value,
}

impl Entry {
    fn new(input: &str, row: &Value) -> Self {
        Self {
            input: input.to_owned(),
            seal: digest(&(input, row)),
            row: row.clone(),
        }
    }

    pub(super) fn graph(input: &str, graph: &Value) -> Option<Self> {
        (graph["version"] == 1 && graph["complete"] == true && graph["verified"] == false)
            .then(|| Self::new(input, graph))
    }

    pub(super) fn document(input: &str, row: &Value) -> Option<Self> {
        let r = &row["report"];
        let base = &r["baseline"];
        let audit = &r["audit"];
        if row["verified"] != true
            || row["state"] != "verified"
            || row["fingerprint"] != digest(&row["bindings"])
            || row["diagnostics"] != r["diagnostics"]
            || r["version"] != 1
            || r["state"] != "verified"
            || r["verified"] != true
            || r["unit"] != row["path"]
            || r["revision"] != row["revision"]
            || r["resolution"]["complete"] != true
            || r["resolution"]["mir"]["revision"] != row["revision"]
            || base["version"] != 2
            || base["revision"] != row["revision"]
            || base["unit"] != r["unit"]
            || base["targets"].as_array()?.is_empty()
            || !base["holes"].as_array()?.is_empty()
            || !r["diagnostics"].as_array()?.is_empty()
            || audit["version"] != 1
            || audit["audited"] != true
            || audit["policy"]["foundation"]
                != json!(crate::settings::Settings::default().foundation)
            || !audit["policy"]["additional"].as_array()?.is_empty()
            || audit["comparison"]["corresponds"] != true
            || audit["comparison"]["revision"] != row["revision"]
            || audit["comparison"]["unit"] != row["path"]
            || audit["comparison"]["environment"] != base["environment"]
            || r["first"]["request"]["params"] != r["second"]["request"]["params"]
            || r["first"]["request"]["params"]["code"] != r["emission"]["code"]
            || r["first"]["request"]["params"]["names"] != r["emission"]["names"]
            || row["bindings"]["inputs"] != input
        {
            return None;
        }
        let mut last = 0;
        for (stage, record) in [
            ("baseline", &base["original"]),
            ("resolved", &base["resolved"]),
            ("first", &r["first"]),
            ("second", &r["second"]),
        ] {
            let req = &record["request"];
            let result = &record["result"];
            let id = req["id"].as_u64()?;
            if id <= last
                || req["version"] != 2
                || req["method"] != "verify"
                || req["params"]["closure"] != 1
                || result["status"] != "accepted"
                || audit["inventories"][stage].as_object()?.is_empty()
                || evidence::validate_result(result, &req["params"]).is_err()
                || closure::inventories(result).ok()? != audit["inventories"][stage]
            {
                return None;
            }
            last = id;
        }
        if row["bindings"] != bindings(input, r) {
            return None;
        }
        Some(Self::new(input, row))
    }

    pub(super) fn get(&self, input: &str) -> Option<&Value> {
        (input == self.input && self.seal == digest(&(input, &self.row))).then_some(&self.row)
    }

    #[cfg(test)]
    pub(super) fn corrupt(&mut self) {
        self.row["complete"] = Value::Null;
    }
}

fn exchange(record: &Value) -> String {
    let result = &record["result"];
    let fields = result
        .as_object()
        .into_iter()
        .flatten()
        .filter(|(k, _)| *k != "timingsNs")
        .collect::<std::collections::BTreeMap<_, _>>();
    digest(&(&record["request"]["params"], fields))
}

fn roots(input: &str, r: &Value) -> Value {
    let first = &r["first"]["result"];
    let mut roots = json!({});
    for section in ["declarations", "auxiliaryEvidence"] {
        for decl in first[section].as_array().into_iter().flatten() {
            let Some(name) = decl["name"].as_str() else {
                continue;
            };
            let inventory = &r["audit"]["inventories"]["first"][name];
            // Include the whole verified scope. A changed local dependency
            // can leave this root's own constant reference byte-identical.
            let mut row = json!({
                "inputs":input,
                "name":name,"owner":decl["owner"],"kind":decl["kind"],
                "type":digest(&decl["typeExpr"]),"body":digest(&decl["bodyExpr"]),
                "instances":digest(&(&decl["instances"],&decl["typeExpr"],&decl["bodyExpr"])),
                "dependencies":inventory["dependencies"],"axioms":inventory["axioms"]
            });
            row["fingerprint"] = json!(digest(&row));
            roots[name] = row;
        }
    }
    roots
}

fn bindings(input: &str, report: &Value) -> Value {
    let base = &report["baseline"];
    json!({
        "inputs":input,
        "resolution":digest(&report["resolution"]),
        "baseline":digest(&(&base["targets"],&base["environment"],&base["holes"],
            exchange(&base["original"]),exchange(&base["resolved"]))),
        "candidate":digest(&(&report["emission"],&report["derivations"])),
        "evidence":digest(&(exchange(&report["first"]),exchange(&report["second"]),
            &report["audit"],&report["diagnostics"],&report["state"])),
        "roots":roots(input, report)
    })
}

pub(super) fn document(path: &str, source: &str, input: &str, report: Value) -> Value {
    let bindings = bindings(input, &report);
    let mut row = json!({
        "path":path,"revision":sha256(source.as_bytes()),"fingerprint":digest(&bindings),
        "bindings":bindings,"state":report["state"],"verified":report["verified"],
        "diagnostics":report["diagnostics"]
    });
    row["report"] = report;
    row
}
