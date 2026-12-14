//! In-memory controls for name transport and project metadata. They never
//! confer proof status. The integration probe supplies the real Lean checks.
use crate::{
    modules::{self, Linked, Package},
    project_conversion::{
        candidate,
        layout::{compare_layout, Manuscript},
    },
    settings::{self, Settings},
};
use serde_json::{json, Value};
use std::collections::BTreeMap;

const BASE: &str = "module Data
export value
private define hidden : ℕ = 0
public define value : ℕ = hidden + 1
";
const ARTICLE: &str = "import Numbers.Data
title \"Symbols\"
section \"Identity\"
-- value remains a name in prose
reference Numbers.Data.value
lemma cited
  show Numbers.Data.value = Numbers.Data.value
proof
  by reflexivity
end
reference cited
";
const RECOVERED: &str = "define LathProject0 : ℕ = ( 0 : ℕ )
define LathProject1 : ℕ = LathProject0 + 1
theorem LathProject2
  show LathProject1 = LathProject1
proof
  by Lean rfl
end
";

fn settings(name: &str) -> Settings {
    Settings {
        package: Some(settings::Package {
            name: name.to_owned(),
            version: "1.0.0".into(),
        }),
        ..Settings::default()
    }
}

fn fixture(base: &str, article: &str, test: impl FnOnce(&Value, Linked, &[Package<'_>])) {
    let base_sources = BTreeMap::from([("File.lath".into(), base.into())]);
    let main_sources = BTreeMap::from([("Proof.lath".into(), article.into())]);
    let numbers = settings("Numbers");
    let mut paper = settings("Paper");
    paper.dependencies.insert(
        "Numbers".into(),
        settings::Dependency {
            path: "lib".into(),
            version: "1.0.0".into(),
        },
    );
    let packages = [
        Package {
            path: "",
            sources: &main_sources,
            settings: &paper,
        },
        Package {
            path: "lib",
            sources: &base_sources,
            settings: &numbers,
        },
    ];
    let mut views = Linked::new();
    let mut receipt =
        modules::link_retaining(&packages, Some("manifest"), Some(&mut views)).unwrap();
    receipt["revisions"] = json!({"lib/File.lath":settings::sha256(base.as_bytes()),"Proof.lath":settings::sha256(article.as_bytes())});
    receipt["snapshot"] = json!("snapshot");
    receipt["lockSha256"] = json!("lock");
    receipt["settings"] = json!(paper);
    test(&receipt, views, &packages);
}

#[test]
fn checked_projection() {
    fixture(BASE, ARTICLE, |receipt, views, packages| {
        let original = Manuscript::new(receipt, views, None).unwrap();
        let metadata = &original.metadata["modules"];
        assert_eq!(metadata[0]["name"], "Numbers.Data");
        assert_eq!(metadata[1]["name"], "Paper.Proof");
        assert_eq!(metadata[0]["declarations"][0]["visibility"], "private");
        assert_eq!(metadata[0]["exports"], json!(["Numbers.Data.value"]));
        assert_eq!(
            metadata[1]["declarations"][0]["dependencies"],
            json!(["Numbers.Data.value"])
        );
        assert_eq!(
            metadata[1]["declarations"][0]["closure"],
            json!(["Numbers.Data.hidden", "Numbers.Data.value"])
        );
        assert!(original
            .projection
            .contains("show LathProject1 = LathProject1"));
        assert!(!original.projection.contains("private"));
        let restored = original
            .restore(receipt, packages, None, RECOVERED)
            .unwrap();
        let result = &restored.files["Proof.lath"];
        assert!(result.contains("lemma cited"));
        assert!(result.contains("by Lean rfl"));
        assert!(result.contains("show Numbers.Data.value = Numbers.Data.value"));
        assert!(result.contains("-- value remains a name in prose"));
        assert!(restored.files["lib/File.lath"].contains("private define hidden : ℕ = ( 0 : ℕ )"));
        assert!(restored.files["lib/File.lath"].contains("public define value"));
        for bad in [
            RECOVERED.replace("LathProject1 = LathProject1", "LathProject0 = LathProject0"),
            RECOVERED.replace("LathProject2", "swapped"),
            RECOVERED.replace("theorem LathProject2", "private theorem LathProject2"),
            RECOVERED.replace("LathProject0 + 1", "1"),
            format!("{RECOVERED}define extra : ℕ = 0\n"),
        ] {
            assert!(
                original.restore(receipt, packages, None, &bad).is_err(),
                "{bad}"
            );
        }
    });
}

#[test]
fn metadata_tampering() {
    fixture(BASE, ARTICLE, |receipt, views, _| {
        let original = Manuscript::new(receipt, views, None).unwrap();
        let metadata = &original.metadata;
        let mut bundle = metadata.clone();
        bundle["lean"] = json!("untrusted text");
        assert_eq!(candidate(metadata, &bundle).unwrap(), "untrusted text");
        for path in [
            "/snapshot",
            "/lockSha256",
            "/version",
            "/modules/0/name",
            "/modules/0/declarations/0/visibility",
            "/modules/1/declarations/0/alias",
            "/modules/1/declarations/0/closure",
            "/modules/1/paper/0",
            "/lean",
        ] {
            let mut altered = bundle.clone();
            *altered.pointer_mut(path).unwrap() = Value::Null;
            assert!(candidate(metadata, &altered).is_err(), "{path}");
            if path.starts_with("/modules/") {
                assert!(
                    compare_layout(&metadata["modules"], &altered["modules"]).is_err(),
                    "{path}"
                );
            }
        }
        bundle["verified"] = json!(true);
        assert!(candidate(metadata, &bundle).is_err());
    });
}

#[test]
fn ambiguous_aliases() {
    let source=format!("{ARTICLE}theorem bound\nlet LathProject0 : ℕ\nshow LathProject0 = LathProject0\nproof\nby reflexivity\nend\n");
    fixture(BASE, &source, |receipt, views, packages| {
        let manuscript = Manuscript::new(receipt, views, None).unwrap();
        let other = &manuscript.metadata["modules"][0]["declarations"][0]["alias"];
        assert_ne!(other, "LathProject0");
        assert!(manuscript.projection.contains("let LathProject0 : ℕ"));
        let recovered = manuscript
            .restore(receipt, packages, None, &manuscript.projection)
            .unwrap();
        assert_eq!(recovered.files["Proof.lath"], source);
    });
}

#[test]
fn invalid_projects() {
    for declaration in [
        "define add_comm : ℕ = 1\n",
        "private define add_zero : ℕ = 0\n",
        "private lemma rfl\nshow (1 : ℕ) = 1\nproof\nby reflexivity\nend\n",
        "axiom mul_one\nshow (1 : ℕ) = 1\nend\n",
        "lemma independent\nlet le_refl : ℕ\nshow le_refl = le_refl\nproof\nby reflexivity\nend\n",
        "lemma local\nlet n : ℕ\nshow n = n\nproof\nhave mul_comm : n = n by reflexivity\nby mul_comm\nend\n",
    ] {
        let err = modules::standalone(declaration).unwrap_err();
        assert!(err.message.starts_with("module.capture:"), "{declaration} {err:?}");
    }
    fixture(BASE, ARTICLE, |receipt, views, _| {
        let mut stale = views.clone();
        stale.get_mut("Paper.Proof").unwrap().0.push(' ');
        assert!(Manuscript::new(receipt, stale, None).is_err());
        let mut changed = receipt.clone();
        changed["modules"][1]["references"] = json!([]);
        assert!(Manuscript::new(&changed, views, None).is_err());
    });
    for keyword in ["axiom", "conjecture"] {
        let source = format!("{ARTICLE}{keyword} unknown\n  show ⊥\nend\n");
        fixture(BASE, &source, |receipt, views, _| {
            assert!(
                matches!(Manuscript::new(receipt,views,None),Err(e) if e.message.starts_with(&format!("project_conversion.{keyword}:")))
            );
        });
    }
}
