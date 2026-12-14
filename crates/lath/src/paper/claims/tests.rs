use super::*;
use crate::{
    modules,
    settings::{sha256, Settings},
};

const BASE: &str = "module Base\ndefine next(n : ℕ) : ℕ = n + 1\n";
const RESULT: &str = "module Result
import Base
axiom original
show ∀ n : ℕ, n = n
end
lemma dependent
show ∀ m : ℕ, m = m
proof
by original
end
theorem indirect
show ∀ k : ℕ, k = k
proof
by dependent
end
theorem higher
let n : ℕ
show n < Base.next n
proof
by Lean lt_add_one n
end
conjecture trial
show ⊥
end
lemma openClaim
show ⊥
proof
by ?missing
end
lemma downstream
show ⊥
proof
by openClaim
end
";

fn units(source: &str) -> Vec<Unit> {
    linked(BASE, source)
}

fn linked(base: &str, source: &str) -> Vec<Unit> {
    let sources = BTreeMap::from([
        ("Base.lath".to_string(), base.to_string()),
        ("Result.lath".to_string(), source.to_string()),
    ]);
    let settings = Settings::default();
    let mut views = BTreeMap::new();
    let graph = modules::link_retaining(
        &[modules::Package {
            path: "",
            sources: &sources,
            settings: &settings,
        }],
        None,
        Some(&mut views),
    )
    .unwrap();
    graph["modules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|link| {
            let name = link["name"].as_str().unwrap().to_owned();
            let path = link["path"].as_str().unwrap().to_owned();
            let (source, resolution) = views.remove(&name).unwrap();
            Unit {
                name,
                path,
                source,
                resolution,
                link: link.clone(),
            }
        })
        .collect()
}

#[test]
fn dependencies_and_holes() {
    let mut inputs = units(RESULT);
    let rows = assess(None, &inputs, &[], 512).unwrap();
    for (name, expected) in [
        ("Base.next", "unavailable"),
        ("Result.higher", "unavailable"),
        ("Result.original", "axiom"),
        ("Result.dependent", "rejected"),
        ("Result.indirect", "rejected"),
        ("Result.trial", "conjecture"),
        ("Result.openClaim", "incomplete"),
        ("Result.downstream", "incomplete"),
    ] {
        assert_eq!(
            rows[name]["state"], expected,
            "{name}: {}",
            rows[name]["diagnostics"]
        );
        assert_eq!(rows[name]["verified"], false);
    }
    assert_eq!(rows["Result.original"]["authorized"], false);
    assert_eq!(
        rows["Result.openClaim"]["diagnostics"][0]["code"],
        "proof.hole"
    );
    let hole = &rows["Result.openClaim"]["holes"][0];
    assert_eq!(hole["name"], "?missing");
    assert_eq!(hole["goal"], json!(["⊥", "Prop"]));
    let mut missing = units(RESULT);
    missing[1].link["references"] = json!([]);
    assert!(assess(None, &missing, &[], 512).is_err());
    inputs[0].source.push_str("-- change");
    assert!(assess(None, &inputs, &[], 512).is_err());
}

#[test]
fn identifiers_survive_projection_without_global_capture() {
    let base = "-- LathPaper0XDecl0\nmodule Base\nprivate define hidden : ℕ = 0\ndefine exposed : ℕ = hidden + 1\n";
    let result = "module Result\nimport Base\nlemma hidden\nshow Base.exposed = Base.exposed\nproof\nby reflexivity\nend\n";
    let originals = linked(base, result);
    let rows = assess(None, &originals, &[], 512).unwrap();
    let catalog = projection::catalog(&originals, &[]).unwrap();
    let ids = ["Base.hidden", "Base.exposed", "Result.hidden"];
    for (index, id) in ids.iter().enumerate() {
        let row = &rows[*id];
        assert_eq!(row["id"], *id);
        assert_eq!(row["name"], id.rsplit_once('.').unwrap().1);
        assert_eq!(row["state"], "unavailable");
        let projected_unit = projection::build(&catalog, index, "LathPaper1X").unwrap();
        let origins = &projected_unit.origins;
        let projected = &projected_unit.source;
        if index == 0 {
            assert_eq!(row["projection"]["source"], *projected);
        } else {
            assert!(row["projection"].is_null());
        }
        assert_eq!(origins.len(), index + 1);
        for (i, origin) in origins.iter().enumerate() {
            assert_eq!(origin["id"], ids[i]);
            assert_eq!(origin["name"], format!("LathPaper1XDecl{i}"));
            let source = if i == 2 { result } else { base };
            assert_eq!(origin["revision"], sha256(source.as_bytes()));
            let slice = |field: &str| {
                let range = &origin[field];
                range[0].as_u64().unwrap() as usize..range[1].as_u64().unwrap() as usize
            };
            let expected = source[slice("source")]
                .replace("Base.exposed", "LathPaper1XDecl1")
                .replace("exposed", "LathPaper1XDecl1")
                .replace(
                    "hidden",
                    if i == 2 {
                        "LathPaper1XDecl2"
                    } else {
                        "LathPaper1XDecl0"
                    },
                );
            assert_eq!(&projected[slice("projected")], expected);
        }
    }
}

#[test]
fn exact_approvals() {
    let revision = sha256(RESULT.as_bytes());
    let approved = [(revision.as_str(), "original")];
    let inputs = units(RESULT);
    let rows = assess(None, &inputs, &approved, 512).unwrap();
    assert_eq!(rows["Result.original"]["authorized"], true);
    let direct = &rows["Result.dependent"];
    assert_eq!(direct["state"], "unavailable", "{}", direct["diagnostics"]);
    assert_eq!(
        direct["proof"]["state"], "pending",
        "{}",
        direct["proof"]["diagnostics"]
    );
    assert_eq!(
        direct["projection"]["origins"][0]["assumptions"][0]["formula"],
        "∀ n : ℕ, n = n"
    );
    assert_eq!(direct["axioms"], json!(["Result.original"]));
    let catalog = projection::catalog(&inputs, &approved).unwrap();
    for (i, d) in catalog
        .iter()
        .enumerate()
        .filter(|(_, d)| matches!(d.name, "higher" | "indirect"))
    {
        let p = projection::build(&catalog, i, "LathProject").unwrap();
        let report = completion::inspect(&p.source, d.id, 512);
        assert_eq!(
            report["state"], "pending",
            "{}\n{}",
            p.source, report["diagnostics"]
        );
    }
    for changed in [
        RESULT.replace("n = n", "n = 1"),
        format!("-- note\n{RESULT}"),
    ] {
        let changed = assess(None, &units(&changed), &approved, 512).unwrap();
        assert_eq!(changed["Result.original"]["authorized"], false);
        assert_eq!(changed["Result.dependent"]["state"], "rejected");
    }
    let duplicate = "axiom shared\nshow ⊥\nend\n";
    let pin = sha256(duplicate.as_bytes());
    let twins = assess(
        None,
        &linked(duplicate, duplicate),
        &[(&pin, "shared")],
        512,
    )
    .unwrap();
    for row in twins.values() {
        assert_eq!(row["authorized"], false);
    }
    let open="axiom required\nlet P : Prop\nassume h : P\nshow P\nend\ntheorem bad\nshow ⊥\nproof\nby required\nend\n";
    let pin = sha256(open.as_bytes());
    let unsafe_use = assess(None, &units(open), &[(&pin, "required")], 512).unwrap();
    assert_eq!(unsafe_use["Result.bad"]["state"], "unavailable");
    assert!(unsafe_use["Result.bad"]["projection"].is_null());
}

#[cfg(feature = "qualification")]
#[test]
fn checked_and_conditional() {
    let mut worker = Worker::start(std::time::Duration::from_secs(180)).unwrap();
    let inputs = units(RESULT);
    let revision = sha256(RESULT.as_bytes());
    let approved = [(revision.as_str(), "original")];
    let rows = assess(Some(&mut worker), &inputs, &approved, 512).unwrap();
    for (name, state) in [
        ("Base.next", "verified"),
        ("Result.higher", "verified"),
        ("Result.dependent", "conditional"),
        ("Result.indirect", "conditional"),
    ] {
        let row = &rows[name];
        assert_eq!(
            row["state"], state,
            "{name}: {}\n{}",
            row["diagnostics"], row["projection"]
        );
        assert_eq!(row["verified"], state == "verified");
        let proof = &row["proof"];
        assert_eq!(proof["completion"]["evidence"], "checked");
        assert_eq!(proof["audit"]["comparison"]["corresponds"], true);
        assert_eq!(
            proof["first"]["result"]["declarations"],
            proof["second"]["result"]["declarations"]
        );
        if state == "conditional" {
            assert_eq!(row["axioms"], json!(["Result.original"]));
        }
    }
    // A supplied premise may be cited, but it cannot silently solve an
    // automatic step that precedes the author's explicit citation.
    let contradiction="axiom exceptional\nshow ⊥\nend\nlemma explicitUse\nshow ⊥\nproof\nby exceptional\nend\nlemma implicitUse\nshow ⊥\nproof\nhave earlier : ⊥ by automatic reasoning\nby exceptional\nend\n";
    let pin = sha256(contradiction.as_bytes());
    let checks = assess(
        Some(&mut worker),
        &units(contradiction),
        &[(&pin, "exceptional")],
        512,
    )
    .unwrap();
    assert_eq!(checks["Result.explicitUse"]["state"], "conditional");
    assert_eq!(checks["Result.explicitUse"]["verified"], false);
    assert_eq!(checks["Result.implicitUse"]["verified"], false);
    assert_eq!(
        checks["Result.implicitUse"]["diagnostics"][0]["code"],
        "paper.implicit_premise"
    );
    worker.close();
    let failed = assess(Some(&mut worker), &inputs, &approved, 512).unwrap();
    assert_eq!(failed["Base.next"]["state"], "unavailable");
    assert_eq!(failed["Result.dependent"]["state"], "unavailable");
    assert_eq!(failed["Result.openClaim"]["state"], "incomplete");
    assert!(failed.values().all(|v| v["verified"] == false));
}
