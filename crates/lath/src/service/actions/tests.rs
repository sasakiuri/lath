use super::*;
use crate::packages;

fn input(command: &str, unit: &str, source: &str, budget: u16) -> Call {
    Call {
        command: command.into(),
        version: 2,
        unit: unit.into(),
        source: source.into(),
        receipt: packages::memory(source, unit, Some(budget)).unwrap(),
        ..Default::default()
    }
}

const CHAIN:&str = "lemma chain\r\nlet a,b,c : ℝ\r\nassume h : a ≤ b\r\nassume k : b < c\r\nshow a < c\r\nproof\r\n  by\t?join  -- π\r\nend\r\n";

fn step(decl: &str, selector: &str) -> Params {
    Params {
        declaration: Some(decl.into()),
        step: Some(selector.into()),
        ..Default::default()
    }
}

#[test]
fn search_requires_complete_evidence() {
    let mut session = Session::default();
    for (source, decl, selector, budget, code) in [
        (CHAIN.to_owned(), "chain", "?join", 0, "proof.search_limit"),
        (
            CHAIN.replace("assume k : b < c\r\n", ""),
            "chain",
            "?join",
            512,
            "proof.unresolved",
        ),
    ] {
        let call = input("prove", "Main.lath", &source, budget);
        let mut out = session.action(&call, &step(decl, selector), None).unwrap();
        assert_eq!(classify(&call, &out), 1);
        assert_eq!(out["diagnostics"][0]["code"], code);
        assert_eq!(out["verified"], false);
        assert!(out["after"].is_null() && out["replacement"].is_null());
        out["exitCode"] = json!(0);
        out["state"] = json!("verified");
        out["verified"] = json!(true);
        out["diagnostics"] = json!([]);
        assert_eq!(classify(&call, &out), 3);
    }
    assert!(session.worker.is_none());
}

#[cfg(feature = "qualification")]
#[test]
fn live_candidates_and_conversions() {
    let mut session = Session::default();
    let missing = |call: &Call, mut report: Value, path: &str| {
        *report.pointer_mut(path).unwrap() = Value::Null;
        assert_eq!(classify(call, &report), 3, "{path}");
    };
    for (source, decl, selector, reason) in [
        (CHAIN, "chain", "?join", "automatic reasoning"),
        ("lemma sub\nlet A : Set ℕ\nshow A ⊆ A\nproof\nby ?step\nend", "sub", "?step", "Lean Set.Subset.refl A"),
        ("lemma ordered\nlet a,b : ℕ\nassume h : a ≤ b\nassume k : b ≤ a\nshow a = b\nproof\nby ?step\nend", "ordered", "?step", "Lean le_antisymm h k"),
        ("lemma forwardOr\nlet P,Q : Prop\nassume h : P\nshow P ∨ Q\nproof\nby ?step\nend", "forwardOr", "?step", "Lean Or.inl h"),
        ("lemma backwardOr\nlet P,Q : Prop\nassume h : Q\nshow P ∨ Q\nproof\nby ?step\nend", "backwardOr", "?step", "Lean Or.inr h"),
        ("lemma iffBoth\nlet P,Q : Prop\nassume h : P → Q\nassume k : Q → P\nshow P ↔ Q\nproof\nby ?step\nend", "iffBoth", "?step", "Lean Iff.intro h k"),
        ("lemma subBoth\nlet A,B,C : Set ℕ\nassume h : A ⊆ B\nassume k : B ⊆ C\nshow A ⊆ C\nproof\nby ?step\nend", "subBoth", "?step", "Lean Set.Subset.trans h k"),
        (
            "lemma keep\nlet P : Prop\nassume h : P\nassume k : P\nshow P\nproof\nby ?p\nend",
            "keep",
            "?p",
            "Lean h",
        ),
        (
            "lemma swap\nlet x, y : ℝ\nshow x + y = y + x\nproof\nby ?c\nend",
            "swap",
            "?c",
            "Lean add_comm x y",
        ),
        (
            "lemma point\nlet x : ℕ\nassume h : ∀ y : ℕ, y = y\nshow x = x\nproof\nby ?x\nend",
            "point",
            "?x",
            "Lean h x",
        ),
    ] {
        let call = input("prove", "Main.lath", source, 512);
        let report = session.action(&call, &step(decl, selector), None).unwrap();
        assert_eq!(report["diagnostics"], json!([]), "{decl}");
        assert_eq!(classify(&call, &report), 0);
        assert_eq!(report["candidate"]["rank"], 1);
        assert_eq!(report["source"], source.replace(selector, reason));
        assert_eq!(report["applied"], false);
        assert_eq!(report["after"]["statementPreserved"], true);
        for path in [
            "/after/first/result/closure",
            "/after/second/result/declarations",
            "/after/audit/inventories",
            "/after/comparison/expected",
            "/candidate/reference",
            "/source",
        ] {
            missing(&call, report.clone(), path);
        }
    }
    let source = format!("{CHAIN}lemma other\nshow ⊥\nproof\nby ?another\nend");
    let call = input("prove", "Main.lath", &source, 512);
    let report = session
        .action(&call, &step("chain", "?join"), None)
        .unwrap();
    assert_eq!(classify(&call, &report), 1);
    assert_eq!(report["verified"], false);
    assert_eq!(report["state"], "incomplete");
    for (command, unit, source) in [
        (
            "import",
            "Example.lean",
            concat!(
                "-- λ\r\n",
                include_str!("../../../../../examples/larger.lean")
            ),
        ),
        (
            "export",
            "Example.lath",
            include_str!("../../../../../examples/larger.lath"),
        ),
    ] {
        let call = input(command, unit, source, 512);
        let report = session.action(&call, &Params::default(), None).unwrap();
        assert_eq!(classify(&call, &report), 0, "{}", report["diagnostics"]);
        let endpoint = if command == "import" {
            "original"
        } else {
            "import"
        };
        for field in [
            "declarations",
            "mapping",
            "declarations/0/name",
            "mapping/0",
        ] {
            missing(&call, report.clone(), &format!("/{endpoint}/{field}"));
        }
        let mut changed = report.clone();
        let code = &mut changed[endpoint]["evidence"]["request"]["params"]["code"];
        if command == "import" {
            assert_ne!(*code, source);
        }
        *code = json!(format!("{}\n", code.as_str().unwrap()));
        assert_eq!(classify(&call, &changed), 3);
        for path in [
            "/text",
            "/original",
            "/replay/second/result",
            "/replay/audit/inventories",
            "/lowLevel/inventories",
            "/fidelity/proofStructure",
        ] {
            missing(&call, report.clone(), path);
        }
    }
    let call = input("import", "Other.lean", "#check Nat", 512);
    let failed = session.action(&call, &Params::default(), None).unwrap();
    assert_eq!(classify(&call, &failed), 1);
    assert!(failed["text"].is_null());
    assert_eq!(failed["original"]["submitted"], false);
    assert_eq!(failed["source"], call.source);
}
