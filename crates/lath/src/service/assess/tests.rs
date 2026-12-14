use super::*;

const TRUE: &str = "lemma selfEqual\n  let n : ℕ\n  show n = n\nproof\n  by reflexivity\nend\n";

fn request(source: &str) -> Call {
    Call {
        unit: "Main.lath".into(),
        source: source.to_owned(),
        receipt: packages::memory(source, "Main.lath", None).unwrap(),
        ..Default::default()
    }
}

// A rejected local plan can establish a negative observation in these tests.
// No hand-assembled payload can serve as a successful proof control.
fn rejected(source: &str) -> Value {
    let call = request(source);
    let mut result = record(&call, 512);
    let doc = completion::inspect(source, &call.unit, 512);
    assert!(matches!(
        doc["state"].as_str(),
        Some("incomplete" | "rejected")
    ));
    result["units"] = json!([{"name":call.unit,"path":call.unit,"source":source}]);
    result["unitsSha256"] = json!(sha256(result["units"].to_string().as_bytes()));
    result["diagnostics"] = doc["diagnostics"].clone();
    result["document"] = doc;
    result
}

#[test]
fn missing_inputs() {
    let rejected = rejected(&TRUE.replace("reflexivity", "?gap"));
    for key in [
        "document",
        "unitsSha256",
        "units",
        "diagnostics",
        "version",
        "mode",
        "receipt",
        "snapshot",
        "revision",
        "budget",
    ] {
        let mut broken = rejected.clone();
        broken.as_object_mut().unwrap().remove(key);
        assert_eq!(summary(&broken).unwrap_err().exit, 3, "{key}");
    }
    let mut changed = rejected;
    changed["receipt"]["settings"]["budget"] = json!(0);
    assert!(summary(&changed).is_err());
}

#[test]
fn unresolved_obligations() {
    for (source, code) in [
        (TRUE.replace("reflexivity", "?open"), "proof.hole"),
        (
            "axiom unpaid\nshow ∀ n : ℕ, n = n\nend\n".into(),
            "axiom.unapproved",
        ),
        ("conjecture trial\nshow ⊥\nend\n".into(), "proof.conjecture"),
    ] {
        let report = rejected(&source);
        let stages = summary(&report).unwrap();
        for key in ["compilation", "verification", "axioms", "obligations"] {
            let view = &stages[key];
            assert_eq!(view["exitCode"], 1);
            assert_eq!(view["passed"], false);
            assert!(items(&view["diagnostics"])
                .iter()
                .any(|r| r["code"] == code));
        }
    }
}

#[cfg(feature = "qualification")]
#[test]
fn checked_evidence() {
    let mut session = Session::default();
    let report = session.assessment(&request(TRUE), None).unwrap();
    let stages = summary(&report).unwrap();
    for key in ["compilation", "verification", "axioms", "obligations"] {
        assert_eq!(stages[key]["passed"], true, "{}", stages[key]);
        assert_eq!(stages[key]["declarations"][0]["id"], "selfEqual");
    }
    assert_eq!(stages["obligations"]["declarations"][0]["checked"], 1);
    for key in [
        "/document/baseline/targets/0/code",
        "/document/baseline/original/result/closure",
        "/document/baseline/resolved/result/declarations/0/typeExpr",
        "/document/first/request/id",
        "/document/second/result/declarations/0/bodyExpr",
        "/document/audit/inventories/first/selfEqual/axioms",
        "/document/audit/comparison/corresponds",
        "/document/resolution/obligations",
        "/document/completion/entries/0/term",
        "/document/completion/entries/0/status",
        "/document/completion/entries/0/goal",
        "/document/emission/origins",
    ] {
        let mut broken = report.clone();
        *broken.pointer_mut(key).unwrap() = Value::Null;
        assert!(summary(&broken).is_err(), "{key}");
    }
    let empty = session
        .assessment(&request("-- Only a comment\n"), None)
        .unwrap();
    assert!(items(&empty["diagnostics"])
        .iter()
        .any(|r| r["code"] == "proof.empty"));
    assert_eq!(
        summary(&empty).unwrap()["compilation"]["exitCode"],
        1,
        "{}",
        empty["diagnostics"]
    );
    let false_claim = TRUE
        .replace("n = n", "n = n + 1")
        .replace("reflexivity", "Lean rfl");
    let rejected = session.assessment(&request(&false_claim), None).unwrap();
    let stages = summary(&rejected).unwrap();
    assert_eq!(
        stages["compilation"]["exitCode"], 0,
        "{}",
        stages["compilation"]
    );
    assert_eq!(
        stages["verification"]["exitCode"], 1,
        "{}",
        stages["verification"]
    );
}
