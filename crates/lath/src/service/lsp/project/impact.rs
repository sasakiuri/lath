//! Compare direct declaration inputs against disk, then follow the new
//! dependency graph. Paths explain an edit. Only a fresh assessment can
//! supply proof status, including for declarations outside those paths.
use super::{Definition, Document, Index, Project};
use crate::{
    paper::claims::projection::Declaration,
    service::{
        assess, ci,
        lsp::{jobs::Answer, rpc},
        select, Call,
    },
    settings::sha256,
    worker::Worker,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, VecDeque};

const MISSING: (i32, &str) = (-32803, "Incomplete project assessment");

pub(super) fn fingerprint(d: &Declaration, catalog: &[Declaration]) -> String {
    let [a, b] = d.source;
    let mut row = d.row.clone();
    // Transitive changes are explained by paths from the changed inputs.
    // Do not misclassify every dependent as a direct edit.
    row["closure"] = Value::Null;
    let targets: Vec<_> = d.uses.iter().map(|(_, i)| catalog[*i].id).collect();
    sha256(
        json!([
            d.unit.path,
            d.unit.link["imports"],
            &d.unit.source[a..b],
            row,
            targets
        ])
        .to_string()
        .as_bytes(),
    )
}

impl Index {
    fn row(&self, d: &Definition) -> &Value {
        &self.units[d.file].link["declarations"][d.row]
    }

    fn visible(&self, d: &Definition, doc: &Document) -> bool {
        self.units[d.file].path == doc.unit || self.row(d)["exported"] == true
    }

    // A breadth-first walk from each changed declaration yields one shortest
    // witness per affected claim. Source order breaks ties in a diamond.
    fn paths(&self, doc: &Document, changes: &[bool]) -> Option<Vec<Vec<Value>>> {
        let n = self.definitions.len();
        let mut users = vec![Vec::new(); n];
        for (i, d) in self.definitions.iter().enumerate() {
            for &dependency in &d.direct {
                users[dependency].push(i);
            }
        }
        let mut paths = vec![Vec::new(); n];
        let mut remaining = rpc::LIMIT;
        for (origin, &changed) in changes.iter().enumerate() {
            if !changed {
                continue;
            }
            let mut queue = VecDeque::from([origin]);
            let mut previous = vec![None; n];
            previous[origin] = Some(origin);
            while let Some(i) = queue.pop_front() {
                if self.visible(&self.definitions[i], doc) {
                    let mut path = Vec::new();
                    let mut step = i;
                    loop {
                        let d = &self.definitions[step];
                        let id = self
                            .visible(d, doc)
                            .then(|| self.row(d)["id"].as_str())
                            .flatten();
                        remaining = remaining.checked_sub(id.map_or(4, str::len) + 1)?;
                        path.push(json!(id));
                        if step == origin {
                            break;
                        }
                        step = previous[step]?;
                    }
                    path.reverse();
                    paths[i].push(Value::Array(path));
                }
                for &next in &users[i] {
                    if previous[next].is_none() {
                        previous[next] = Some(i);
                        queue.push_back(next);
                    }
                }
            }
        }
        Some(paths)
    }

    fn describe(&self, doc: &Document, base: &Index, evaluation: &Value) -> Option<Value> {
        let mut old = BTreeMap::new();
        for d in &base.definitions {
            old.insert(base.row(d)["id"].as_str()?, d);
        }
        let mut changed = Vec::new();
        for d in &self.definitions {
            let prior = old.remove(self.row(d)["id"].as_str()?);
            changed.push(prior.is_none_or(|entry| d.fingerprint != entry.fingerprint));
        }
        let removed: Vec<_> = old
            .into_iter()
            .filter_map(|(id, d)| base.visible(d, doc).then_some(id))
            .collect();
        let paths = self.paths(doc, &changed)?;
        let claims = &evaluation["assessment"]["claims"];
        let checks = select::items(&evaluation["summary"]["verification"]["declarations"]);
        if checks.len() != self.definitions.len() {
            return None;
        }
        let mut visible = BTreeMap::new();
        for (i, paths) in paths.into_iter().enumerate() {
            let d = &self.definitions[i];
            let id = self.row(d)["id"].as_str()?;
            let claim = &claims[id];
            let check = &checks[i];
            if check["id"] != id
                || claim["id"] != id
                || claim["verified"] != check["verified"]
                || claim["state"] != check["state"]
            {
                return None;
            }
            if !self.visible(d, doc) {
                continue;
            }
            let codes: Vec<_> = select::items(&claim["diagnostics"])
                .iter()
                .filter_map(|entry| entry["code"].as_str())
                .collect();
            visible.insert(id, json!({
                "location":self.location(d.file, d.span)?, "revision":claim["revision"],
                "state":claim["state"], "verified":check["verified"], "codes":codes,
                "coreSha256":check["coreSha256"], "statementPreserved":check["statementPreserved"],
                "changed":changed[i], "affected":!paths.is_empty(), "paths":paths
            }));
        }
        let state = match evaluation["exitCode"].as_u64()? {
            0 if evaluation["verified"] == true => "verified",
            1 if claims
                .as_object()?
                .values()
                .any(|c| c["state"] == "incomplete") =>
            {
                "incomplete"
            }
            1 => "rejected",
            _ => "unavailable",
        };
        let mut result = doc.status(state);
        result["claims"] = json!(visible);
        result["removed"] = json!(removed);
        Some(result)
    }
}

impl Project {
    fn preview(
        &self,
        doc: &Document,
        index: &Index,
        mut evaluation: Value,
        book: Option<&[u8]>,
    ) -> Answer {
        if self.receipt["snapshot"] != doc.snapshot || evaluation["exitCode"] == 3 {
            return Err(MISSING);
        }
        // Move the checked claims, including blocked claims, out of the
        // reviewed assessment. No display claim is checked a second time.
        let Value::Object(table) = evaluation["assessment"]["claims"].take() else {
            return Err(MISSING);
        };
        let mut claims: BTreeMap<_, _> = table.into_iter().collect();
        let names: Vec<_> = index
            .units
            .iter()
            .map(|u| select::names(&u.resolution))
            .collect();
        let checks = select::items(&evaluation["summary"]["verification"]["declarations"]);
        if checks.len() != index.definitions.len() || claims.len() != checks.len() {
            return Err(MISSING);
        }
        for (definition, check) in index.definitions.iter().zip(checks) {
            let declaration = index.row(definition);
            let id = declaration["id"].as_str().ok_or(MISSING)?;
            let claim = claims.get_mut(id).ok_or(MISSING)?;
            if check["id"] != id
                || check["state"] != claim["state"]
                || check["verified"] != claim["verified"]
                || declaration["dependencies"] != claim["dependencies"]
                || index.units[definition.file].link["revision"] != claim["revision"]
                || claim["state"] == "unavailable"
            {
                return Err(MISSING);
            }
            for hole in claim["holes"].as_array_mut().ok_or(MISSING)? {
                let goal =
                    select::render(&hole["goal"], &names[definition.file], true).ok_or(MISSING)?;
                hole["display"] = json!(goal);
            }
        }
        let mut page = crate::paper::preview(&self.receipt, &index.units, book, claims)
            .map_err(|_| (-32803, "The current manuscript cannot be rendered"))?;
        for check in checks {
            let name = check["id"].as_str().ok_or(MISSING)?;
            if let Some(node) = page["graph"].get_mut(name) {
                node["coreSha256"] = check["coreSha256"].clone();
                node["statementPreserved"] = check["statementPreserved"].clone();
            }
        }
        let mut result = doc.status(page["state"].as_str().ok_or(MISSING)?);
        // The view conveys per-declaration evidence, never an independent
        // project certificate. Project verification includes other packages.
        result["verified"] = json!(false);
        result["article"] = page;
        Ok(result)
    }

    pub(in crate::service::lsp) fn assess(
        &self,
        doc: &Document,
        worker: &mut Worker,
        preview: bool,
    ) -> Answer {
        let index = self
            .index()
            .map_err(|_| (-32803, "The project cannot be linked"))?;
        let call = Call {
            version: 2,
            command: "verify".into(),
            receipt: self.receipt.clone(),
            ..Default::default()
        };
        let (book, executable) = self.base.disk.resources();
        let report =
            assess::linked_assessment(&call, index.units.clone(), book, &executable, worker)
                .map_err(|_| MISSING)?;
        let evaluation = ci::evaluation(&call, report).map_err(|_| MISSING)?;
        let mut result = if preview {
            self.preview(doc, index, evaluation, book)?
        } else {
            index
                .describe(doc, &self.base.index, &evaluation)
                .ok_or(MISSING)?
        };
        result["baseSnapshot"] = self.base.receipt["snapshot"].clone();
        result["lockSha256"] = self.base.receipt["lockSha256"].clone();
        result["overlays"] = json!(self.edits.keys().collect::<Vec<_>>());
        Ok(result)
    }
}
