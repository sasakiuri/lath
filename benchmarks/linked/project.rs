//! Read-only public project measurements for the development host.
//! Never issue a project certificate. The caller must separately compare
//! every claim with its original and a fresh serial verification.

use super::{digest, graph, proof, Entry, Session};
use crate::{
    packages,
    paper::{self, claims, claims::projection, Unit},
    service,
    settings::sha256,
    Error,
};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path, sync::Arc, time::Duration};

fn missing() -> Error {
    Error::new(0, "incremental.project: missing locked proof evidence")
}

struct Record {
    key: String,
    seal: String,
    bytes: Arc<[u8]>,
}

impl Record {
    fn admit(key: String, mut row: Value) -> Result<Self, Error> {
        let report = row["proof"].take();
        let source = row["projection"]["source"].as_str().ok_or_else(missing)?;
        let path = row["id"].as_str().ok_or_else(missing)?;
        if row["verified"] != true
            || row["state"] != "verified"
            || ["diagnostics", "axioms", "holes"]
                .iter()
                .any(|k| row[*k] != json!([]))
            || report["completion"]["evidence"] != "checked"
        {
            return Err(missing());
        }
        let mut doc = proof::document(path, source, &key, report);
        // Use the same admission checks as standalone verification, including
        // independent correspondence and all four ordered kernel inventories.
        Entry::document(&key, &doc).ok_or_else(missing)?;
        row["proof"] = doc["report"].take();
        let bytes: Arc<[u8]> = serde_json::to_vec(&row).map_err(|_| missing())?.into();
        let seal = digest(&(&key, sha256(&bytes)));
        Ok(Self { key, seal, bytes })
    }

    fn matches(&self, key: &str) -> bool {
        self.key == key && self.seal == digest(&(key, sha256(&self.bytes)))
    }
}

type Records = BTreeMap<String, Record>;

/// The immutable claim bytes are the complete unmodified production rows,
/// including worker IDs and counters. A client cannot supply cache entries.
pub struct Report {
    pub linked: Value,
    pub reused: Vec<String>,
    pub invalidated: Vec<String>,
    rows: Vec<Arc<[u8]>>,
}

impl Report {
    pub fn claims(&self) -> impl Iterator<Item = &[u8]> {
        self.rows.iter().map(AsRef::as_ref)
    }
}

pub struct Project {
    session: Session,
    records: Records,
}

impl Project {
    pub fn start(timeout: Duration) -> Result<Self, Error> {
        Ok(Self {
            session: Session::start(timeout)?,
            records: Records::new(),
        })
    }

    /// A separate fresh worker, empty cache and no retained entries.
    pub fn serial(root: &Path, timeout: Duration) -> Result<Report, Error> {
        Self::start(timeout)?.check(root)
    }

    pub fn check(&mut self, root: &Path) -> Result<Report, Error> {
        // Neither an aborted call nor a changed lock can revive an old entry.
        let prior = std::mem::take(&mut self.records);
        let session = &mut self.session;
        let (report, next) = packages::with_manuscript(root, |linked, views, book, executable| {
            if !session.worker.bound_to(executable)
                || linked["complete"] != true
                || linked["verified"] != false
                || linked["proofState"] != "unchecked"
                || linked.get("diagnostics").is_some()
                || linked.get("revision").is_some()
                || !linked["lockSha256"].is_string()
                || !linked["snapshot"].is_string()
            {
                return Err(missing());
            }
            let mut fields = linked.as_object().ok_or_else(missing)?.clone();
            let snapshot = fields.remove("snapshot").ok_or_else(missing)?;
            if snapshot != digest(&fields) {
                return Err(missing());
            }
            let units = service::project_units(&linked["modules"], views).ok_or_else(missing)?;
            paper::check_project(&linked, &units, book)?;
            verify(session, linked, &units, prior)
        })?;
        if !session.worker.bound_to(&session.guard.executable()) {
            session.shutdown();
            return Err(Error::new(0, super::ENVIRONMENT));
        }
        self.records = next;
        Ok(report)
    }
}

fn scope(linked: &Value, environment: &Value) -> Result<String, Error> {
    let mut external = linked["inputs"].as_object().ok_or_else(missing)?.clone();
    let revisions = linked["revisions"].as_object().ok_or_else(missing)?;
    for (path, revision) in revisions {
        // Inputs cover only the root package. Bind all dependency bytes,
        // including both physical copies of a shared diamond predecessor.
        match external.remove(path) {
            Some(local) if local == *revision => (),
            Some(_) => return Err(missing()),
            None => {
                external.insert(path.clone(), revision.clone());
            }
        }
    }
    // File bytes enter graph::documents through each module and recursively
    // through every searched import. Keep the complete path inventory, too.
    Ok(digest(&(
        "locked-project-1",
        environment,
        &linked["manifestSha256"],
        &linked["lockSha256"],
        &linked["environmentSha256"],
        &linked["settings"],
        &linked["order"],
        revisions.keys().collect::<Vec<_>>(),
        external,
    )))
}

fn verify(
    session: &mut Session,
    linked: Value,
    units: &[Unit],
    mut prior: Records,
) -> Result<(Report, Records), Error> {
    let budget = linked["settings"]["budget"]
        .as_u64()
        .filter(|b| *b <= 4096)
        .ok_or_else(missing)? as u16;
    let declarations = projection::catalog(units, &[])?;
    let prefix = (0..128)
        .map(|i| format!("LathPaper{i}X"))
        .find(|p| units.iter().all(|u| !u.source.contains(p)))
        .ok_or_else(missing)?;
    let documents = graph::documents(&linked, &scope(&linked, &session.environment)?);
    if declarations.is_empty() || documents.len() != units.len() {
        return Err(missing());
    }
    let mut inputs = BTreeMap::new();
    for (u, doc) in units.iter().zip(documents) {
        if doc["path"] != u.path || linked["revisions"][&u.path] != u.link["revision"] {
            return Err(missing());
        }
        inputs.insert(
            u.name.as_str(),
            digest(&(&doc["fingerprint"], &u.resolution)),
        );
    }
    let mut report = Report {
        linked,
        reused: Vec::new(),
        invalidated: Vec::new(),
        rows: Vec::new(),
    };
    let mut previous = BTreeMap::new();
    let mut next = Records::new();
    let mut remaining = 4_usize * 1024 * 1024 * 1024;
    for (index, d) in declarations.iter().enumerate() {
        let projection = projection::build(&declarations, index, &prefix).ok_or_else(missing)?;
        let key = digest(&(
            inputs.get(d.unit.name.as_str()).ok_or_else(missing)?,
            index,
            d.id,
            &projection.source,
            &projection.origins,
        ));
        let entry = match prior.remove(d.id) {
            Some(record) if record.matches(&key) => {
                report.reused.push(d.id.to_owned());
                record
            }
            other => {
                if other.is_some() {
                    report.invalidated.push(d.id.to_owned());
                }
                drop(other);
                let row = claims::verify_one(
                    &mut session.worker,
                    &declarations,
                    index,
                    &previous,
                    budget,
                    &prefix,
                )?;
                if row["id"] != d.id
                    || row["projection"]["source"] != projection.source
                    || row["projection"]["origins"].as_array() != Some(&projection.origins)
                {
                    return Err(missing());
                }
                Record::admit(key, row)?
            }
        };
        remaining = remaining
            .checked_sub(entry.bytes.len())
            .ok_or_else(|| Error::new(0, "incremental.limit: project evidence"))?;
        previous.insert(d.id.to_owned(), json!({"state":"verified"}));
        report.rows.push(Arc::clone(&entry.bytes));
        if next.insert(d.id.to_owned(), entry).is_some() {
            return Err(missing());
        }
    }
    report.invalidated.extend(prior.into_keys());
    Ok((report, next))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_incomplete_or_tampered_claims() {
        let claim = json!({"id":"Example.one","verified":true,"state":"verified",
            "diagnostics":[],"holes":[],"axioms":[],"projection":{"source":"lemma one"},
            "proof":{"verified":true,"state":"verified","completion":{"evidence":"checked"}}});
        assert!(Record::admit("a".into(), claim).is_err());
        let mut record = Record {
            key: "a".into(),
            seal: digest(&("a", sha256(b"original"))),
            bytes: Arc::from(b"original".as_slice()),
        };
        assert!(record.matches("a"));
        assert!(!record.matches("b"));
        record.bytes = Arc::from(b"tampered".as_slice());
        assert!(!record.matches("a"));
    }

    #[test]
    fn keep_external_inputs_and_both_dependency_paths() {
        let linked = json!({"inputs":{"A.lath":"a","refs.bib":"citations"},
            "revisions":{"A.lath":"a","Left/Base.lath":"b","Right/Base.lath":"b"},
            "order":["Base","A"],"manifestSha256":"manifest","lockSha256":"lock",
            "settings":{"budget":512},"environmentSha256":"env"});
        let key = scope(&linked, &json!("host")).unwrap();
        assert_ne!(key, scope(&linked, &json!("other")).unwrap());
        for path in [
            "/inputs/refs.bib",
            "/revisions/Left~1Base.lath",
            "/revisions/Right~1Base.lath",
            "/manifestSha256",
            "/lockSha256",
            "/environmentSha256",
            "/settings/budget",
            "/order/0",
        ] {
            let mut changed = linked.clone();
            *changed.pointer_mut(path).unwrap() = json!("edited");
            assert_ne!(key, scope(&changed, &json!("host")).unwrap());
        }
        let mut edited = linked;
        edited["revisions"]["A.lath"] = json!("new");
        assert!(scope(&edited, &json!("host")).is_err());
        edited["inputs"]["A.lath"] = json!("new");
        // Root source bytes change the module and its importers, not siblings.
        assert_eq!(key, scope(&edited, &json!("host")).unwrap());
    }
}
