use super::*;

fn sample() -> Snapshot {
    Snapshot::new(
        "Editor",
        BTreeMap::from([
            ("A.lath".into(), "module A\ndefine initial : ℕ = 1\n".into()),
            (
                "B.lath".into(),
                "module B\nimport A\ndefine middle : ℕ = initial\n".into(),
            ),
            (
                "C.lath".into(),
                "module C\nimport B\ndefine last : ℕ = middle\n".into(),
            ),
        ]),
        512,
    )
}

#[test]
fn binds_every_input() {
    let source = sample();
    let fingerprint = |s: &Snapshot| {
        let mut update = Update::new(s, &json!({"schema":1}), 1);
        update.stamp();
        update.report["fingerprint"].clone()
    };
    let expected = fingerprint(&source);
    for change in 0..7 {
        let mut other = source.clone();
        match change {
            0 => other.project.push('2'),
            1 => other.budget += 1,
            2 => other.policy.clear(),
            3 => other.toolchain.push('!'),
            4 => other.schema += 1,
            5 => {
                other.sources.remove("A.lath");
            }
            _ => other
                .sources
                .get_mut("A.lath")
                .unwrap()
                .push_str("-- edit\n"),
        }
        assert_ne!(digest(&source), digest(&other));
        assert_ne!(expected, fingerprint(&other));
        assert_eq!(other.gate().is_err(), matches!(change, 2..=4));
    }
    let mut input = source;
    input.sources.insert("../escape.lath".into(), "".into());
    assert!(graph::mode(&input).is_err());
}

#[test]
fn protects_cached_evidence() {
    let graph = graph::link(&sample()).unwrap();
    let mut entry = Entry::graph("input", &graph).unwrap();
    let mut output = entry.get("input").unwrap().clone();
    output["verified"] = json!(true);
    assert_eq!(entry.get("input"), Some(&graph));
    assert!(entry.get("other").is_none());
    assert!(Entry::graph("input", &output).is_none());
    assert!(Entry::document(
        "input",
        &json!({"verified":true,"report":{"version":1,"verified":true,"state":"verified"}})
    )
    .is_none());
    entry.corrupt();
    assert!(entry.get("input").is_none());
}

#[test]
fn rejects_late_publication() {
    let ticket = Ticket::new(1, "revision".into());
    let foreign = Ticket::new(1, "revision".into());
    assert!(!ticket.current(Some(&foreign)));
    assert!(ticket.current(Some(&ticket)));
    assert!(!ticket.matches("edited"));
    ticket.start(None).unwrap();
    let cancellation = ticket.clone();
    std::thread::spawn(move || cancellation.cancel())
        .join()
        .unwrap();
    assert_eq!(ticket.publish(), Err("incremental.cancelled"));
    let newer = Ticket::new(2, "revision".into());
    newer.start(None).unwrap();
    newer.supersede();
    assert_eq!(newer.publish(), Err(ticket::STALE));
    let completed = Ticket::new(3, "revision".into());
    completed.start(None).unwrap();
    completed.publish().unwrap();
    assert_eq!(completed.publish(), Err(ticket::STALE));
    assert_eq!(completed.start(None), Err(ticket::STALE));
}

#[test]
fn records_transitive_imports() {
    let mut source = sample();
    assert_eq!(graph::mode(&source).unwrap(), "modules");
    let before = graph::link(&source).unwrap();
    assert_eq!(before["verified"], false);
    let docs = graph::documents(&before, "scope");
    assert_eq!(docs[2]["bindings"]["imports"]["B"], docs[1]["fingerprint"]);
    assert_eq!(docs[1]["bindings"]["imports"]["A"], docs[0]["fingerprint"]);
    assert_eq!(
        docs[2]["bindings"]["declarations"][0]["closure"],
        json!(["A.initial", "B.middle"])
    );
    source
        .sources
        .get_mut("A.lath")
        .unwrap()
        .push_str("define newName : ℕ = 0\n");
    let after = graph::documents(&graph::link(&source).unwrap(), "scope");
    assert_eq!(docs[2]["revision"], after[2]["revision"]);
    assert_ne!(docs[2]["fingerprint"], after[2]["fingerprint"]);
    source.sources.remove("A.lath");
    assert!(graph::link(&source)
        .unwrap_err()
        .message
        .starts_with("module.missing"));
}

#[test]
fn bounds_evidence_storage() {
    let row = |n: u64| {
        json!({"report":{"first":{
            "request":{"id":n},"result":{"timingsNs":{"elaboration":n,"audit":n,"search":n}}
        }}})
    };
    let max = row(u64::MAX);
    let width = serde_json::to_vec(&max).unwrap().len();
    assert_eq!(proof::EVIDENCE_LIMIT, 128 * 1024 * 1024);
    let left = proof::remaining(&max, width * 2).unwrap();
    for n in [0, 1, 9, 10, 1000, u64::MAX] {
        assert_eq!(proof::remaining(&row(n), left + 1), Some(1));
        assert_eq!(proof::remaining(&row(n), left), Some(0));
        assert_eq!(proof::remaining(&row(n), left - 1), None);
    }
}

#[cfg(feature = "qualification")]
#[test]
fn rejects_incomplete_kernel_evidence() {
    let path = "Live.lath";
    let source = "theorem same\nlet x : ℕ\nshow x + x = x + x\nproof\nby reflexivity\nend";
    let input = Snapshot::new("Test", BTreeMap::from([(path.into(), source.into())]), 64);
    let mut session = Session::start(Duration::from_secs(180)).unwrap();
    let executable = session.guard.executable();
    assert!(executable.is_absolute());
    assert!(session.worker.launched_as(&executable));
    assert!(session.worker.live(&executable));
    assert!(!session.worker.live(Path::new("lean")));
    let checked = session.check(&input);
    assert_eq!(checked["verified"], true, "{}", checked["diagnostics"]);
    let row = &checked["documents"][0];
    let key = row["bindings"]["inputs"].as_str().unwrap();
    assert!(Entry::document(key, row).is_some());
    assert!(Entry::document("foreign", row).is_none());
    // Even with new public fingerprints computed from a damaged record, the
    // private entry constructor must require all four valid closure audits.
    for pointer in [
        "/baseline/original/result/closure",
        "/baseline/resolved/result/closure",
        "/first/result/closure",
        "/second/result/closure",
        "/first/result/declarations/0/bodyExpr",
        "/second/result/declarations/0/instances",
        "/first/result/declarations/0/axioms",
        "/audit/inventories/first/same/dependencies",
        "/audit/policy/foundation",
        "/audit/comparison/revision",
    ] {
        let mut broken = row["report"].clone();
        *broken.pointer_mut(pointer).unwrap() = Value::Null;
        let forged = proof::document(path, source, key, broken);
        assert!(Entry::document(key, &forged).is_none(), "{pointer}");
    }
    session.cache.documents.get_mut(path).unwrap().corrupt();
    let recovered = session.check(&input);
    assert_eq!(recovered["reused"], json!([]));
    assert_eq!(recovered["verified"], true);
    assert_eq!(recovered["documents"][0]["bindings"], row["bindings"]);
    let request = |doc: &Value| doc["report"]["first"]["request"]["id"].as_u64().unwrap();
    assert!(request(&recovered["documents"][0]) > request(row));

    // Revoke after a real check but before publication. Neither the late
    // result nor the previous sealed entry can outlive this worker.
    let ticket = session.begin(&input);
    ticket.start(Some(session.worker.cancellation())).unwrap();
    let late = derive::verify(&mut session.worker, source, path, input.budget);
    assert_eq!(late["verified"], true);
    ticket.cancel();
    assert_eq!(ticket.publish(), Err("incremental.cancelled"));
    assert!(!session.worker.live(&executable));
    let restarted = session.check(&input);
    assert_eq!(restarted["reused"], json!([]));
    assert_eq!(restarted["verified"], true);
    assert!(session.worker.launched_as(&executable));
    assert!(session.worker.live(&executable));
    assert_eq!(restarted["documents"][0]["bindings"], row["bindings"]);
}
