//! Source-level policy for an isolated manuscript. Source references cannot
//! reveal hidden Lean constants, prove a goal or replace the kernel audit.

use super::{diagnostics, resolve_with_policy};
use crate::{settings::sha256, Error};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Resolve approvals to identities before collecting obligations. A trusted
/// caller approves exact bytes and a name, never an arbitrary spelling at a
/// use site. Duplicate labels cannot identify a single approved declaration.
pub(super) fn approved_ids<'a>(mir: &'a Value, approvals: &[(&str, &str)]) -> HashSet<&'a str> {
    if approvals.is_empty() {
        return HashSet::new();
    }
    let mut labels = HashMap::new();
    for row in mir["nodes"].as_array().into_iter().flatten() {
        let name = if row["kind"] == "declaration" {
            row["name"].as_str()
        } else if row["form"] == "equation" {
            row["value"].as_str()
        } else {
            None
        };
        if let Some(name) = name {
            let id = if row["form"] == "axiom" && row["status"] == "unchecked" {
                row["id"].as_str()
            } else {
                None
            };
            labels.entry(name).and_modify(|id| *id = None).or_insert(id);
        }
    }
    approvals
        .iter()
        .filter(|(revision, _)| mir["revision"] == *revision)
        .filter_map(|(_, name)| labels.get(name).copied().flatten())
        .collect()
}

/// Assess explicit premises for the supplied revision only. Pass an empty
/// slice to deny all user axioms. Each approval is (source SHA-256, name).
/// `complete` covers only local diagnostics and open obligations. The
/// `axioms` lists describe source dependencies, not kernel inventories.
/// Even a clean result is pending typed correspondence and proof checking.
pub fn assess(source: &str, unit: &str, approvals: &[(&str, &str)]) -> Result<Value, Error> {
    let mut report = resolve_with_policy(source, unit, &BTreeMap::new(), approvals)?;
    let mut declarations = report["declarations"].take();
    let mut issues = report["diagnostics"].take();
    let nodes = report["mir"]["nodes"].as_array().into_iter().flatten();
    let mut forms = HashMap::new();
    let mut imports = HashMap::new();
    for node in nodes {
        if node["kind"] == "declaration" {
            forms.insert(&node["id"], &node["form"]);
        } else if node["kind"] == "module" && node["form"] == "import" {
            imports.insert(&node["origin"], &node["name"]);
        }
    }
    // This entry point has no project resolution environment.
    if !imports.is_empty() {
        let diagnostics = issues.as_array_mut().unwrap();
        for syntax in report["mir"]["syntax"].as_array().unwrap() {
            if let Some(name) = imports.get(&syntax["id"]) {
                diagnostics.push(json!({
                    "code":"module.unresolved", "origin":syntax["id"], "span":syntax["span"], "name":name
                }));
            }
        }
        diagnostics.sort_by_key(|issue| issue["span"][0].as_u64());
    }
    let mut rejected = issues
        .as_array()
        .unwrap()
        .iter()
        .any(|issue| diagnostics::state(issue["code"].as_str().unwrap_or("")) == "rejected");
    let mut incomplete = forms.is_empty() || !issues.as_array().unwrap().is_empty();
    let mut axioms = BTreeSet::new();
    for decl in declarations.as_array_mut().unwrap() {
        let form = forms
            .get(&decl["id"])
            .ok_or_else(|| Error::new(0, "missing declaration identity"))?;
        decl["form"] = (*form).clone();
        // The resolver has already followed every source 'refers' edge by
        // identity, including indirect dependencies through definitions.
        let mut used: BTreeSet<_> = decl["dependencies"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(Value::as_str)
            .filter(|name| axioms.contains(*name))
            .map(str::to_owned)
            .collect();
        if decl["form"] == "axiom" {
            let name = decl["name"].as_str().unwrap().to_owned();
            axioms.insert(name.clone());
            used.insert(name);
            // Only approved identities with no typing, scope or dependency
            // failures survive diagnostics in the pending state.
            let allowed = decl["state"] == "pending";
            decl["authorized"] = json!(allowed);
            if allowed {
                decl["state"] = json!("axiom");
            }
        } else if decl["state"] == "pending" && !used.is_empty() {
            decl["state"] = json!("conditional_pending");
        }
        decl["axioms"] = json!(used);
        match decl["state"].as_str() {
            Some("axiom" | "pending" | "conditional_pending") => (),
            Some("incomplete" | "conjecture") => incomplete = true,
            _ => rejected = true,
        }
    }
    let state = if rejected {
        "rejected"
    } else if incomplete {
        "incomplete"
    } else if !axioms.is_empty() {
        "conditional_pending"
    } else {
        "pending"
    };
    report["unit"] = json!(unit);
    report["revision"] = json!(sha256(source.as_bytes()));
    report["state"] = json!(state);
    report["axioms"] = json!(axioms);
    report["kernelAudit"] = Value::Null;
    report["complete"] = json!(!incomplete && !rejected);
    report["declarations"] = declarations;
    report["diagnostics"] = issues;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    const BASE: &str = "axiom original\nshow ∀ n : ℕ, n = n\nend\n";
    const DIRECT: &str = "lemma dependent\nshow ∀ x : ℕ, x = x\nproof\nby original\nend\n";
    const INDIRECT: &str = "theorem indirect\nshow ∀ n : ℕ, n = n\nproof\nby dependent\nend\n";
    const SEPARATE: &str =
        "theorem separate\nshow ∀ n : ℕ, n = n\nproof\ntake n\nby reflexivity\nend\n";

    fn check(source: &str, approvals: &[(&str, &str)], state: &str, states: &[&str]) -> Value {
        let report = assess(source, "Main", approvals).unwrap();
        assert_eq!(report["unit"], "Main");
        assert_eq!(report["revision"], sha256(source.as_bytes()));
        assert_eq!(report["verified"], false);
        assert_eq!(report["kernelAudit"], Value::Null);
        assert_eq!(report["state"], state, "{}", report["diagnostics"]);
        let actual: Vec<_> = report["declarations"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["state"].as_str().unwrap())
            .collect();
        assert_eq!(actual, states, "{}", report["diagnostics"]);
        report
    }

    fn contains(report: &Value, code: &str) -> bool {
        report["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|issue| issue["code"] == code)
    }

    #[test]
    fn approval_is_exact_and_transitive() {
        let source = [BASE, DIRECT, INDIRECT, SEPARATE].concat();
        let revision = sha256(source.as_bytes());
        let permit = [(revision.as_str(), "original")];
        let denied = ["rejected", "rejected", "rejected", "pending"];
        for approvals in [
            vec![],
            vec![("wrong", "original")],
            vec![(&revision, "Original")],
        ] {
            let report = check(&source, &approvals, "rejected", &denied);
            assert!(contains(&report, "axiom.unapproved"));
            assert!(contains(&report, "proof.rejected_dependency"));
            assert_eq!(report["declarations"][0]["authorized"], false);
        }
        let allowed = check(
            &source,
            &permit,
            "conditional_pending",
            &[
                "axiom",
                "conditional_pending",
                "conditional_pending",
                "pending",
            ],
        );
        assert_eq!(allowed["diagnostics"], json!([]));
        assert_eq!(allowed["declarations"][0]["form"], "axiom");
        assert_eq!(allowed["declarations"][0]["authorized"], true);
        assert_eq!(
            allowed["declarations"][2]["dependencies"],
            json!(["dependent", "original"])
        );
        assert_eq!(allowed["declarations"][2]["axioms"], json!(["original"]));
        assert_eq!(allowed["declarations"][3]["axioms"], json!([]));
        check(&source.replace('\n', "\r\n"), &permit, "rejected", &denied);
        let default = crate::mir::resolve(&source, "Main").unwrap();
        assert_eq!(
            default["diagnostics"],
            check(&source, &[], "rejected", &denied)["diagnostics"]
        );
        assert!(contains(&default, "axiom.unapproved"));
    }

    #[test]
    fn invalid_uses_still_fail() {
        for (base, error) in [
            (BASE.replace("n = n", "n < n"), "proof.reason_type_mismatch"),
            (
                BASE.replace("show ∀ n : ℕ, n = n", "let n : ℕ\nshow n = n"),
                "proof.missing_premise",
            ),
        ] {
            let source = format!("{base}{DIRECT}{INDIRECT}");
            let report = check(
                &source,
                &[(&sha256(source.as_bytes()), "original")],
                "rejected",
                &["axiom", "rejected", "rejected"],
            );
            assert!(contains(&report, error));
            assert!(contains(&report, "proof.rejected_dependency"));
        }
        let report = check(
            DIRECT,
            &[(&sha256(DIRECT.as_bytes()), "original")],
            "rejected",
            &["rejected"],
        );
        assert!(contains(&report, "scope.unbound"));
        assert!(check("lemma", &[], "rejected", &[])["mir"].is_null());
        assert!(assess(BASE, "", &[]).is_err());
        let report = check(
            &format!("import Missing\n{SEPARATE}"),
            &[],
            "rejected",
            &["pending"],
        );
        assert!(contains(&report, "module.unresolved"));
        assert_eq!(report["diagnostics"][0]["span"][0], 0);
        let ill_typed = "axiom invalid\nshow 0 < 1\nend";
        let report = check(
            ill_typed,
            &[(&sha256(ill_typed.as_bytes()), "invalid")],
            "rejected",
            &["rejected"],
        );
        assert!(contains(&report, "type.ambiguous"));
        assert_eq!(report["declarations"][0]["authorized"], false);
    }

    #[test]
    fn open_and_rejected_dependencies_propagate() {
        let conjecture = BASE.replace("axiom", "conjecture");
        check(&conjecture, &[], "incomplete", &["conjecture"]);
        let source = format!("{conjecture}{DIRECT}{INDIRECT}{SEPARATE}");
        let report = check(
            &source,
            &[(&sha256(source.as_bytes()), "original")],
            "rejected",
            &["conjecture", "rejected", "rejected", "pending"],
        );
        assert!(contains(&report, "proof.conjecture"));
        assert_eq!(report["axioms"], json!([]));
        for hole in ["?gap", "sorry", "admit"] {
            let draft = DIRECT.replace(
                "by original",
                &format!("have h : ∀ n : ℕ, n = n by original\nby {hole}"),
            );
            let source = format!("{BASE}{draft}{INDIRECT}{SEPARATE}");
            let report = check(
                &source,
                &[(&sha256(source.as_bytes()), "original")],
                "incomplete",
                &["axiom", "incomplete", "incomplete", "pending"],
            );
            assert!(contains(&report, "proof.hole"));
            assert!(contains(&report, "proof.incomplete_dependency"));
            assert_eq!(report["declarations"][2]["axioms"], json!(["original"]));
            assert_eq!(report["obligations"][1]["name"], hole);
            assert_eq!(report["obligations"][1]["goal"][0], "∀");
        }
    }

    #[test]
    fn approvals_cannot_alias_other_bindings() {
        let homonym = BASE.replace("original", "propext");
        let report = check(&homonym, &[], "rejected", &["rejected"]);
        assert!(contains(&report, "axiom.unapproved"));
        let duplicate = format!("{BASE}{BASE}");
        let report = check(
            &duplicate,
            &[(&sha256(duplicate.as_bytes()), "original")],
            "rejected",
            &["rejected", "rejected"],
        );
        assert!(contains(&report, "scope.duplicate"));
        assert!(report["declarations"]
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d["authorized"] == false));
        let source = format!("{BASE}lemma shadow\nlet P : Prop\nassume original : P\nshow P\nproof\nby original\nend");
        let report = check(
            &source,
            &[(&sha256(source.as_bytes()), "original")],
            "rejected",
            &["axiom", "rejected"],
        );
        assert!(contains(&report, "scope.capture"));
        assert_eq!(report["declarations"][1]["axioms"], json!([]));
        check(
            SEPARATE,
            &[(&sha256(SEPARATE.as_bytes()), "separate")],
            "pending",
            &["pending"],
        );
    }

    #[test]
    fn approved_axioms_are_checked_as_typed_premises() {
        let source = concat!(
            "define zero : ℕ = 0\n",
            "axiom alpha\nshow zero = 0\nend\n",
            "axiom beta\nshow zero < 1\nend\n",
            "lemma both\nshow (zero = 0) ∧ (zero < 1)\nproof\nby conjunction alpha beta\nend\n",
        );
        let revision = sha256(source.as_bytes());
        let report = check(
            source,
            &[(&revision, "beta"), (&revision, "alpha")],
            "conditional_pending",
            &["pending", "axiom", "axiom", "conditional_pending"],
        );
        assert_eq!(
            report["declarations"][3]["dependencies"],
            json!(["alpha", "beta", "zero"])
        );
        assert_eq!(
            report["declarations"][3]["axioms"],
            json!(["alpha", "beta"])
        );
        let report = check(
            source,
            &[(&revision, "alpha")],
            "rejected",
            &["pending", "axiom", "rejected", "rejected"],
        );
        assert!(contains(&report, "axiom.unapproved"));
        let swapped = source.replace("alpha beta", "beta alpha");
        let changed = sha256(swapped.as_bytes());
        let report = check(
            &swapped,
            &[(&changed, "alpha"), (&changed, "beta")],
            "rejected",
            &["pending", "axiom", "axiom", "rejected"],
        );
        assert!(contains(&report, "proof.reason_type_mismatch"));

        let exists = concat!(
            "axiom someNumber\nshow ∃ n : ℕ, n = n\nend\n",
            "lemma witness\nshow ∃ m : ℕ, m = m\nproof\n",
            "obtain x, hx from someNumber\nchoose m = x\nby hx\nend",
        );
        let report = check(
            exists,
            &[(&sha256(exists.as_bytes()), "someNumber")],
            "conditional_pending",
            &["axiom", "conditional_pending"],
        );
        assert_eq!(report["declarations"][1]["axioms"], json!(["someNumber"]));
    }
}
