//! Read-only formatting. The layout engine checks the concrete syntax and
//! trivia. Re-resolve both manuscripts before replaying any completed proof.
//! No formatting response itself certifies a theorem.
use super::{
    repair,
    select::{items, span},
    Call, Fault, Params, Session,
};
use crate::{
    completion, conversion, formatter, mir,
    modules::{self, Linked, Package},
    packages,
    paper::{self, claims, Unit},
    settings::{self, sha256},
    worker::Worker,
    Error,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeSet, HashMap},
    path::Path,
};

fn changed(detail: &str) -> Fault {
    Fault::new("format.changed", format!("Formatting changed {detail}"))
}

fn missing() -> Fault {
    Fault::unavailable("evidence.missing", "Formatting requires complete evidence")
}

pub(super) fn layout(source: &str) -> Result<String, Fault> {
    formatter::format(source).map_err(|e| {
        let code = e
            .message
            .split_once(':')
            .map(|(k, _)| k)
            .filter(|k| k.starts_with("format."))
            .unwrap_or("format.syntax");
        Fault::new(code, e.message.clone()).at([e.offset, e.offset])
    })
}

// A presentation alias may coincide with an in-scope fact. Never suggest a
// rewrite when the human reading and the method parse could disagree.
pub(super) fn unambiguous(graph: &Value) -> Result<(), Fault> {
    let mut declared = BTreeSet::new();
    if let Some(imports) = graph["external"].as_object() {
        for id in imports.keys() {
            if let Some((_, name)) = id.rsplit_once('.') {
                declared.insert(name);
            }
        }
    }
    let mut current = None;
    let mut binders = HashMap::new();
    let mut context = HashMap::<_, Vec<_>>::new();
    let mut owners = HashMap::new();
    for edge in items(&graph["edges"]) {
        let (from, to) = (
            edge["from"].as_str().ok_or_else(missing)?,
            edge["to"].as_str().ok_or_else(missing)?,
        );
        match edge["role"].as_str() {
            Some("reason") => {
                owners.insert(to, from);
            }
            Some("context") => context.entry(from).or_default().push(to),
            _ => (),
        }
    }
    for n in items(&graph["nodes"]) {
        match n["kind"].as_str() {
            Some("declaration") => {
                // A theorem cannot yet reference itself.
                if let Some(prior) = current.replace(n["name"].as_str().ok_or_else(missing)?) {
                    declared.insert(prior);
                }
            }
            Some("binder") => {
                binders.insert(
                    n["id"].as_str().ok_or_else(missing)?,
                    n["name"].as_str().ok_or_else(missing)?,
                );
            }
            Some("reason") if n["form"] == "method" => {
                let name = n["value"].as_str().ok_or_else(missing)?;
                let owner = owners
                    .get(n["id"].as_str().ok_or_else(missing)?)
                    .ok_or_else(missing)?;
                if declared.contains(name)
                    || context
                        .get(owner)
                        .into_iter()
                        .flatten()
                        .any(|id| binders.get(id) == Some(&name))
                {
                    let location = items(&graph["syntax"])
                        .iter()
                        .find(|s| s["id"] == n["origin"])
                        .and_then(|s| span(&s["span"]))
                        .ok_or_else(missing)?;
                    return Err(Fault::new(
                        "format.ambiguous",
                        format!(
                            "The method name {name} also names a visible declaration or binder"
                        ),
                    )
                    .at(location));
                }
            }
            _ => (),
        }
    }
    Ok(())
}

// Removing a redundant pair of parentheses can change a syntax path. Use
// the ordered MIR nodes to construct a bijection, including premise map keys,
// and keep all references, signatures, labels and edge order significant.
fn rename(value: &mut Value, ids: &HashMap<&str, String>) {
    match value {
        Value::String(s) => {
            if let Some(id) = ids.get(s.as_str()) {
                s.clone_from(id);
            }
        }
        Value::Array(values) => {
            for child in values {
                rename(child, ids);
            }
        }
        Value::Object(map) => {
            for (key, mut value) in std::mem::take(map) {
                rename(&mut value, ids);
                map.insert(ids.get(key.as_str()).cloned().unwrap_or(key), value);
            }
        }
        _ => (),
    }
}

fn shape(report: &Value) -> Result<Value, Fault> {
    let graph = &report["mir"];
    if !graph["nodes"].is_array() || !graph["edges"].is_array() || !report["obligations"].is_array()
    {
        return Err(Fault::new(
            "format.syntax",
            "A resolved document is required",
        ));
    }
    unambiguous(graph)?;
    let mut ids = HashMap::new();
    let mut automatic = BTreeSet::new();
    for (i, n) in items(&graph["nodes"]).iter().enumerate() {
        let id = n["id"].as_str().ok_or_else(missing)?;
        if ids.insert(id, format!("#node{i}")).is_some() {
            return Err(missing());
        }
        if let Some(origin) = n["origin"].as_str() {
            ids.entry(origin).or_insert_with(|| format!("#origin{i}"));
        }
        if n["kind"] == "reason" && n["form"] == "automatic" && n["value"] == "auto" {
            automatic.insert(id);
        }
    }
    let mut canonical = json!({
        "nodes":graph["nodes"],"edges":graph["edges"],"external":graph["external"],
        "declarations":report["declarations"],"libraryUses":report["libraryUses"],
        "complete":report["complete"],"diagnostics":report["diagnostics"],
        "obligations":report["obligations"]
    });
    for n in canonical["nodes"].as_array_mut().unwrap() {
        if n["id"].as_str().is_some_and(|id| automatic.contains(id)) {
            n["value"] = json!("automatic reasoning");
        }
    }
    for o in canonical["obligations"].as_array_mut().unwrap() {
        if o["name"] == "auto"
            && o["reason"]
                .as_str()
                .is_some_and(|id| automatic.contains(id))
        {
            o["name"] = json!("automatic reasoning");
        }
    }
    for row in canonical["diagnostics"]
        .as_array_mut()
        .ok_or_else(missing)?
    {
        row.as_object_mut().ok_or_else(missing)?.remove("span");
    }
    rename(&mut canonical, &ids);
    Ok(canonical)
}

fn preserved(before: &Value, after: &Value) -> Result<(), Fault> {
    if shape(before)? != shape(after)? {
        return Err(changed("the resolved manuscript or its proof obligations"));
    }
    // Keep the bytes of strings (including escapes), comments and individual
    // line endings, in addition to the concrete attachment check in layout.
    let retained =
        |token: &&Value| matches!(token["kind"].as_str(), Some("TEXT" | "comment" | "NL"));
    let original = items(&before["mir"]["tokens"]).iter().filter(retained);
    let candidate = items(&after["mir"]["tokens"]).iter().filter(retained);
    if !original
        .map(|t| &t["text"])
        .eq(candidate.map(|t| &t["text"]))
    {
        return Err(changed("prose, comments or line endings"));
    }
    Ok(())
}

fn digest(report: &Value) -> String {
    let mut result = report["first"]["result"].clone();
    result
        .as_object_mut()
        .expect("audited endpoint")
        .remove("timingsNs");
    sha256(&serde_json::to_vec(&result).unwrap())
}

fn checked(id: &str, old: (&str, &Value), new: (&str, &Value)) -> Result<Value, Fault> {
    let ((source, before), (candidate, after)) = (old, new);
    for (text, report) in [old, new] {
        if matches!(report["state"].as_str(), Some("rejected" | "incomplete")) {
            return Err(Fault::new(
                "format.unchecked",
                "Could not replay a completed proof",
            ));
        }
        repair::audited(report, id, text)?;
    }
    if before["audit"]["inventories"] != after["audit"]["inventories"] {
        return Err(changed("the declaration audits"));
    }
    for key in ["first", "second"] {
        conversion::equivalent(&before[key]["result"], &after[key]["result"])
            .map_err(|_| changed("typed declarations, proof terms or dependencies"))?;
    }
    Ok(json!({"id":id,"state":"verified","verified":true,
        "typed":true,"core":true,"audit":true,"before":digest(before),"after":digest(after),
        "sourceRevision":sha256(source.as_bytes()),"candidateRevision":sha256(candidate.as_bytes())}))
}

fn open_issue(code: &str) -> bool {
    matches!(
        code,
        "proof.hole"
            | "proof.incomplete_dependency"
            | "axiom.unapproved"
            | "proof.rejected_dependency"
    )
}

// The paper checker deliberately skips replay for declarations blocked by
// holes or unapproved premises. Such a block cannot excuse another failing
// proof step. Inspect diagnostics on the unprojected declaration itself.
fn open_claim(unit: &Unit, claim: &Value, selected: &str) -> Result<(), Fault> {
    let [start, end] = span(&claim["source"]).ok_or_else(missing)?;
    for issue in items(&unit.resolution["diagnostics"]) {
        let at @ [a, b] = span(&issue["span"]).ok_or_else(missing)?;
        let code = issue["code"].as_str().ok_or_else(missing)?;
        if !(start..end).contains(&a) || open_issue(code) {
            continue;
        }
        // Local resolution withholds an unapproved axiom or an imported
        // proof. Only a direct reference to that very declaration can
        // explain a missing premise. A nearby use is insufficient.
        if code == "proof.missing_premise" {
            let text = unit.source.get(a..b).ok_or_else(missing)?;
            let direct = items(&unit.link["references"]).iter().any(|usage| {
                let Some([lo, hi]) = span(&usage["span"]) else {
                    return false;
                };
                let Some(target) = usage["target"].as_str() else {
                    return false;
                };
                a <= lo
                    && hi == b
                    && matches!(unit.source.get(a..lo).map(str::trim), Some("" | "Lean"))
                    && items(&claim["dependencies"]).contains(&usage["target"])
                    && (items(&claim["axioms"]).contains(&usage["target"])
                        || unit.resolution["mir"]["external"]
                            [format!("declaration:external:{target}")]
                            == "Proof")
            });
            if !text.is_empty() && direct {
                continue;
            }
        }
        let fault = Fault::new(
            code,
            format!(
                "{}: an unresolved claim also contains an invalid step",
                unit.path
            ),
        );
        return Err(if unit.path == selected {
            fault.at(at)
        } else {
            fault
        });
    }
    Ok(())
}

// A manuscript can combine definitions, checked theorems, unapproved
// assumptions and open goals. Reuse exactly the paper's declaration closure
// and per-claim projections. No axiom is approved by formatting.
fn claims(
    mut worker: Option<&mut Worker>,
    before: &[Unit],
    after: &[Unit],
    selected: &str,
    budget: u16,
) -> Result<Vec<Value>, Fault> {
    let old = claims::assess(worker.as_deref_mut(), before, &[], budget)?;
    let new = claims::assess(worker, after, &[], budget)?;
    if !old.keys().eq(new.keys()) {
        return Err(changed("the declaration inventory"));
    }
    let sources = before
        .iter()
        .map(|unit| (unit.path.as_str(), unit))
        .collect::<HashMap<_, _>>();
    let mut proofs = Vec::new();
    for (id, a) in &old {
        let b = &new[id];
        if [
            "state",
            "verified",
            "form",
            "authorized",
            "axioms",
            "dependencies",
            "closure",
        ]
        .into_iter()
        .any(|k| a.get(k) != b.get(k))
        {
            return Err(changed("a claim or its dependencies"));
        }
        match a["state"].as_str() {
            Some("verified") if a["verified"] == true => {
                proofs.push(checked(
                    id,
                    (
                        a["projection"]["source"].as_str().ok_or_else(missing)?,
                        &a["proof"],
                    ),
                    (
                        b["projection"]["source"].as_str().ok_or_else(missing)?,
                        &b["proof"],
                    ),
                )?);
            }
            Some("unavailable") => return Err(missing()),
            Some("axiom" | "conjecture" | "incomplete" | "rejected")
                if a["verified"] == false
                    && [a, b].iter().all(|r| r["proof"].is_null())
                    && (a["state"] != "rejected" || !items(&a["axioms"]).is_empty()) =>
            {
                let path = a["path"].as_str().ok_or_else(missing)?;
                open_claim(sources.get(path).ok_or_else(missing)?, a, selected)?;
                proofs.push(json!({"id":id,"state":a["state"],"verified":false,
                    "typed":null,"core":null,"audit":null,"before":null,"after":null}));
            }
            _ => {
                return Err(Fault::new(
                    "format.unchecked",
                    "Could not replay a manuscript claim",
                ))
            }
        }
    }
    Ok(proofs)
}

fn isolated(source: &str) -> Result<Unit, Fault> {
    let (link, resolution) = modules::standalone(source)?;
    Ok(Unit {
        name: "Projection".into(),
        path: "Projection.lath".into(),
        source: source.into(),
        link,
        resolution,
    })
}

pub(super) fn units(links: &Value, mut views: Linked) -> Result<Vec<Unit>, Fault> {
    let mut units = Vec::new();
    for link in links.as_array().ok_or_else(missing)? {
        let name = link["name"].as_str().ok_or_else(missing)?.to_owned();
        let path = link["path"].as_str().ok_or_else(missing)?.to_owned();
        let (source, resolution) = views.remove(&name).ok_or_else(missing)?;
        if link["revision"] != sha256(source.as_bytes())
            || resolution["mir"]["revision"] != link["revision"]
        {
            return Err(missing());
        }
        units.push(Unit {
            name,
            path,
            source,
            link: link.clone(),
            resolution,
        });
    }
    if units.is_empty() || !views.is_empty() {
        return Err(missing());
    }
    Ok(units)
}

// The linker's signature is a verbatim source slice. Compare the resolved
// signature in the MIR and keep all module names, exports, dependencies,
// references, structure ownership and visibility in the linked comparison.
fn identity(unit: &Unit) -> Value {
    let mut link = unit.link.clone();
    link["revision"] = Value::Null;
    for row in link["declarations"].as_array_mut().unwrap() {
        row["signature"] = Value::Null;
    }
    for row in link["references"].as_array_mut().unwrap() {
        row["span"] = Value::Null;
    }
    link
}

fn relink(call: &Call, text: &str, packages: &[Package<'_>]) -> Result<Vec<Unit>, Fault> {
    let root = packages
        .iter()
        .find(|p| p.path.is_empty())
        .ok_or_else(missing)?;
    let mut local = root.sources.clone();
    if local.insert(call.unit.clone(), text.into()).as_ref() != Some(&call.source) {
        return Err(Fault::new("edit.conflict", "Expected the held manuscript"));
    }
    let revised = packages
        .iter()
        .map(|p| Package {
            path: p.path,
            settings: p.settings,
            sources: if p.path.is_empty() { &local } else { p.sources },
        })
        .collect::<Vec<_>>();
    let mut views = Linked::new();
    let linked = modules::link_retaining(
        &revised,
        call.receipt["manifestSha256"].as_str(),
        Some(&mut views),
    )?;
    units(&linked["modules"], views)
}

fn project(
    worker: &mut Worker,
    root: &Path,
    call: &Call,
    text: &str,
    budget: u16,
) -> Result<Vec<Value>, Fault> {
    packages::with_project(root, |mut receipt, views, book, executable, packages| {
        if !worker.live(executable) {
            return Err(Error::new(
                0,
                "package.environment: the formatter worker expired",
            ));
        }
        for key in [
            "manifestSha256",
            "lockSha256",
            "environmentSha256",
            "revisions",
            "inputs",
        ] {
            if receipt[key].is_null() || receipt[key] != call.receipt[key] {
                return Err(Error::new(
                    0,
                    "package.changed: inconsistent formatting inputs",
                ));
            }
        }
        if let Some(n) = call.receipt["settings"]["budgetOverride"].as_u64() {
            receipt["settings"]["budgetOverride"] = json!(n);
            receipt["settings"]["budget"] = json!(n);
        }
        if receipt["settings"] != call.receipt["settings"] {
            return Err(Error::new(
                0,
                "package.changed: inconsistent formatting settings",
            ));
        }
        let check = || -> Result<Vec<Value>, Fault> {
            let old = units(&receipt["modules"], views)?;
            let new = relink(call, text, packages)?;
            if old.len() != new.len() {
                return Err(changed("the module inventory"));
            }
            for (a, b) in old.iter().zip(&new) {
                if call.receipt["revisions"][&a.path] != a.link["revision"]
                    || identity(a) != identity(b)
                {
                    return Err(changed("a module or its resolved references"));
                }
                preserved(&a.resolution, &b.resolution)?;
            }
            paper::check_project(&receipt, &old, book)?;
            paper::check_project(&receipt, &new, book)?;
            claims(Some(worker), &old, &new, &call.unit, budget)
        };
        let result = check();
        if !worker.live(executable) {
            return Err(Error::new(
                0,
                "package.environment: the formatter worker expired",
            ));
        }
        Ok(result)
    })?
}

impl Session {
    fn standalone_format(
        &mut self,
        call: &Call,
        text: &str,
        budget: u16,
    ) -> Result<Vec<Value>, Fault> {
        let source = &call.source;
        let unit = &call.unit;
        let before = mir::resolve(source, unit)?;
        let after = mir::resolve(text, unit)?;
        preserved(&before, &after)?;
        let nodes = items(&before["mir"]["nodes"]);
        if nodes.iter().any(|n| n["kind"] == "module") {
            return Err(Fault::new(
                "module.namespace",
                "Module formatting requires a locked project",
            ));
        }
        if let Some(diagnostic) = items(&before["diagnostics"])
            .iter()
            .find(|d| !d["code"].as_str().is_some_and(open_issue))
        {
            return Err(Fault::new(
                diagnostic["code"].as_str().ok_or_else(missing)?,
                "A rejected or ambiguous manuscript cannot be formatted",
            )
            .at(span(&diagnostic["span"]).ok_or_else(missing)?));
        }
        let decls = items(&before["declarations"]);
        if decls.is_empty() {
            return Ok(vec![]);
        }
        if before["complete"] == true
            && !nodes.iter().any(|n| {
                n["kind"] == "paper" || matches!(n["form"].as_str(), Some("axiom" | "conjecture"))
            })
        {
            let worker = self.worker()?;
            let a = completion::verify(worker, source, unit, budget);
            let b = completion::verify(worker, text, unit, budget);
            return Ok(vec![checked(unit, (source, &a), (text, &b))?]);
        }
        let worker = if decls.iter().any(|d| d["state"] == "pending") {
            Some(self.worker()?)
        } else {
            None
        };
        let mut rows = claims(
            worker,
            &[isolated(source)?],
            &[isolated(text)?],
            "Projection.lath",
            budget,
        )?;
        if rows.len() == 1 && rows[0]["verified"] == false {
            rows[0]["id"] = json!(unit);
        }
        Ok(rows)
    }

    pub(super) fn format_file(
        &mut self,
        call: &Call,
        p: &Params,
        file: Option<&Path>,
    ) -> Result<Value, Fault> {
        if call.unit.ends_with(".lean") || p.lean == Some(true) {
            return Err(Fault::params("Expected a Lath manuscript"));
        }
        let budget = call.receipt["settings"]["budget"]
            .as_u64()
            .and_then(|b| u16::try_from(b).ok())
            .filter(|b| *b <= 4096)
            .ok_or_else(missing)?;
        // The shared formatter reparses the candidate, renders it a second
        // time and requires byte equality before returning any text.
        let text = layout(&call.source)?;
        let proofs = if call.receipt["mode"] == "project" {
            let root = match file {
                Some(path) => settings::resolve(path, self.root.as_deref(), p.budget)?.root,
                None => self
                    .root
                    .clone()
                    .ok_or_else(|| Fault::params("Missing project root"))?,
            };
            project(self.worker()?, &root, call, &text, budget)?
        } else {
            self.standalone_format(call, &text, budget)?
        };
        let changed = text != call.source;
        let difference = p.check == Some(true) && changed;
        let diagnostics = if difference {
            json!([{"code":"format.difference","message":"The manuscript differs from the checked layout",
                "span":[0,call.source.len()]}])
        } else {
            json!([])
        };
        Ok(
            json!({"verified":false,"text":text,"changed":changed,"state":if difference {"difference"}else{"formatted"},
            "revision":sha256(call.source.as_bytes()),"formattedRevision":sha256(text.as_bytes()),
            "diagnostics":diagnostics,"exitCode":u8::from(difference),
            "evidence":{"idempotent":true,"structure":true,"obligations":true,"comments":true,
                "prose":true,"lineEndings":true,"proofs":proofs}}),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn resolve(s: &str) -> Value {
        let report = mir::resolve(s, "Main").unwrap();
        assert!(report["mir"].is_object(), "{}", report["diagnostics"]);
        report
    }

    #[test]
    fn aliases_and_rebased_arguments_keep_obligations() {
        let source = concat!(
            "lemma sample\nlet f : ℕ → ℕ\nlet n : ℕ\n",
            "assume h : f(n)<=n\nshow f(n)<=n\nproof\nby auto\nend"
        );
        let text = layout(source).unwrap();
        assert!(text.contains("f n ≤ n"));
        assert!(text.contains("by automatic reasoning"));
        let old = resolve(source);
        let new = resolve(&text);
        assert_eq!(old["complete"], true);
        assert_eq!(new["complete"], true);
        preserved(&old, &new).unwrap();
        let mut changed = new;
        changed["obligations"][0]["premises"] = json!({});
        assert_eq!(
            preserved(&old, &changed).unwrap_err().code,
            "format.changed"
        );
    }

    #[test]
    fn rejects_changed_relations_reasons_and_trivia() {
        let source = concat!(
            "prose \"A bound\"\r\nlemma bound\r\nlet x,y : ℝ\r\n",
            "assume h : x ≤ y\r\nassume k : x ≤ y\r\nshow x ≤ y\r\n",
            "proof\r\nby h -- reason\r\nend\r\n"
        );
        let old = resolve(source);
        assert_eq!(old["complete"], true);
        preserved(&old, &resolve(&layout(source).unwrap())).unwrap();
        for mutant in [
            source.replace('≤', "<"),
            source.replace("by h", "by k"),
            source.replace("A bound", "A limit"),
            source.replace("-- reason", "-- other"),
            source.replace("\r\n", "\n"),
        ] {
            assert_eq!(
                preserved(&old, &resolve(&mutant)).unwrap_err().code,
                "format.changed"
            );
        }
    }

    #[test]
    fn refuses_ambiguous_methods_and_missing_audits() {
        let source = "lemma selfEq\nlet n : ℕ\nassume reflexivity : n = n\nshow n = n\nproof\nby reflexivity\nend";
        assert_eq!(
            shape(&resolve(source)).unwrap_err().code,
            "format.ambiguous"
        );
        let unsupported = json!({"verified":true,"state":"verified"});
        assert!(checked("Main", (source, &unsupported), (source, &unsupported)).is_err());
    }

    #[test]
    fn open_claims_reject_unrelated_failures() {
        let source = concat!(
            "lemma gap\nlet x : ℕ\nassume h : x = x\nshow x = x\nproof\n",
            "have bad : x < x by h\nby ?later\nend"
        );
        let check = |s: &str, selected: &str| {
            let old = isolated(s).unwrap();
            let new = isolated(&layout(s).unwrap()).unwrap();
            preserved(&old.resolution, &new.resolution).unwrap();
            claims(None, &[old], &[new], selected, 512)
        };
        let location = source.find("by h").unwrap() + 3;
        let fault = check(source, "Projection.lath").unwrap_err();
        assert_eq!(fault.code, "proof.reason_type_mismatch");
        assert_eq!(fault.span, Some([location, location + 1]));
        assert_eq!(check(source, "Other.lath").unwrap_err().span, None);
        let fixed = source.replace("x < x", "x = x");
        assert_eq!(
            check(&fixed, "Projection.lath").unwrap()[0]["state"],
            "incomplete"
        );
        let dependent = concat!(
            "axiom original\nshow ∀ n : ℕ, n = n\nend\n",
            "lemma dependent\nshow ∀ n : ℕ, n = n\nproof\nby original\nend"
        );
        let rows = check(dependent, "Projection.lath").unwrap();
        assert!(rows.iter().any(|r| r["state"] == "rejected"));
        assert!(rows.iter().all(|r| r["verified"] == false));
    }

    #[test]
    fn open_goals_get_no_proof_credit() {
        let source = "lemma gap\nlet n : ℕ\nshow n = n\nproof\nby ?later\nend";
        let call = Call {
            unit: "Main".into(),
            source: source.into(),
            ..Default::default()
        };
        let mut session = Session::default();
        let rows = session
            .standalone_format(&call, &layout(source).unwrap(), 512)
            .unwrap();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0]["state"], "incomplete");
        assert_eq!(rows[0]["verified"], false);
        assert!(rows[0]["core"].is_null());
        assert!(session.worker.is_none());
        let renamed = source.replace("?later", "?other");
        assert_eq!(
            preserved(&resolve(source), &resolve(&renamed))
                .unwrap_err()
                .code,
            "format.changed"
        );
    }
}
