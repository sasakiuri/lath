//! Public edit stream. Every edit has a clean serial check in a different
//! session plus expectations independent of the two result records.
#![cfg(all(target_os = "linux", target_arch = "x86_64", feature = "qualification"))]

use lath_preview::{
    incremental::{Session, Snapshot},
    packages,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
    time::Duration,
};

const SEED: u64 = 0x04c4_1544_8a03;
const MAIN: &str = "Main.lath";
const KEEP: &str = "Keep.lath";
const ENTRY: &str = "Seed.lath";
const BRIDGE: &str = "Bridge.lath";
const BUDGET: u16 = 64;
const POLICY: &[&str] = &["Classical.choice", "Quot.sound", "propext"];
const LEAN: &str = include_str!("../../../lean-toolchain");

fn hash(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut result = String::with_capacity(64);
    for b in Sha256::digest(bytes) {
        write!(&mut result, "{b:02x}").unwrap();
    }
    result
}
fn digest(value: &Value) -> String {
    hash(&serde_json::to_vec(value).unwrap())
}
fn rows(v: &Value) -> &[Value] {
    v.as_array().expect("required list")
}
fn document<'a>(value: &'a Value, path: &str) -> &'a Value {
    rows(&value["documents"])
        .iter()
        .find(|row| row["path"] == path)
        .unwrap_or_else(|| {
            panic!(
                "missing document {path}, state {}, diagnostics {}",
                value["state"], value["diagnostics"]
            )
        })
}

fn files<const N: usize>(items: [(&str, &str); N]) -> BTreeMap<String, String> {
    items
        .into_iter()
        .map(|(path, source)| (path.to_owned(), source.to_owned()))
        .collect()
}

fn standalone(text: &str) -> Snapshot {
    Snapshot::new("Proofs", files([(MAIN, text)]), BUDGET)
}

// Only transport correlation, clocks and cache accounting may differ.
// In particular do not erase any MIR ID, graph index, text or diagnostic.
fn comparable(record: &mut Value) {
    for field in ["generation", "invalidated", "reused"] {
        record
            .as_object_mut()
            .unwrap()
            .remove(field)
            .expect("cache accounting");
    }
    for doc in record["documents"].as_array_mut().unwrap() {
        for pointer in [
            "/baseline/original",
            "/baseline/resolved",
            "/first",
            "/second",
        ] {
            if let Some(reply) = doc["report"].pointer_mut(pointer).filter(|r| !r.is_null()) {
                assert!(reply["request"]
                    .as_object_mut()
                    .unwrap()
                    .remove("id")
                    .unwrap()
                    .is_u64());
                if reply["result"]["status"] == "accepted" {
                    assert!(reply["result"]
                        .as_object_mut()
                        .unwrap()
                        .remove("timingsNs")
                        .unwrap()
                        .is_object());
                }
            }
        }
    }
}

fn difference(a: &Value, b: &Value, path: String) -> String {
    if let (Some(a), Some(b)) = (a.as_object(), b.as_object()) {
        if a.keys().eq(b.keys()) {
            for (name, x) in a {
                if x != &b[name] {
                    return difference(x, &b[name], format!("{path}.{name}"));
                }
            }
        }
    }
    if let (Some(a), Some(b)) = (a.as_array(), b.as_array()) {
        for (i, (x, y)) in a.iter().zip(b).enumerate() {
            if x != y {
                return difference(x, y, format!("{path}[{i}]"));
            }
        }
    }
    let sample = |v: &Value| v.to_string().chars().take(220).collect::<String>();
    format!("{path}: {} vs {}", sample(a), sample(b))
}

fn equal_records(mut current: Value, mut serial: Value, label: &str) {
    assert_eq!(serial["reused"], json!([]), "clean hit on {label}");
    assert_eq!(serial["invalidated"], json!([]));
    comparable(&mut current);
    comparable(&mut serial);
    assert!(
        current == serial,
        "{label} differs at {}",
        difference(&current, &serial, "root".into())
    );
}

fn expect(value: &Value, state: &str, code: &str, label: &str) {
    assert_eq!(value["version"], 1);
    assert_eq!(value["state"], state, "{label} {}", value["diagnostics"]);
    assert_eq!(value["verified"], state == "verified", "{label}");
    let diagnostics = rows(&value["diagnostics"]);
    if code.is_empty() {
        assert!(diagnostics.is_empty(), "{label} {diagnostics:?}");
    } else {
        assert!(
            diagnostics.iter().any(|d| d["code"] == code),
            "{label} expected {code}: {diagnostics:?}"
        );
    }
}

fn checked_evidence(row: &Value, source: &str) {
    let report = &row["report"];
    assert_eq!(row["verified"], true);
    assert_eq!(report["verified"], true);
    assert_eq!(report["revision"], hash(source.as_bytes()));
    assert_eq!(report["baseline"]["revision"], report["revision"]);
    assert_eq!(report["resolution"]["mir"]["revision"], report["revision"]);
    assert_eq!(report["audit"]["audited"], true);
    assert_eq!(report["audit"]["comparison"]["corresponds"], true);
    assert_eq!(report["audit"]["policy"]["foundation"], json!(POLICY));
    let mut last = 0;
    for reply in [
        &report["baseline"]["original"],
        &report["baseline"]["resolved"],
        &report["first"],
        &report["second"],
    ] {
        let id = reply["request"]["id"].as_u64().unwrap();
        assert!(id > last);
        last = id;
        assert_eq!(reply["request"]["params"]["closure"], 1);
        assert_eq!(reply["result"]["status"], "accepted");
        assert!(!rows(&reply["result"]["closure"]).is_empty());
        assert_eq!(rows(&reply["result"]["declarations"]).len(), 1);
    }
    let core = &report["first"]["result"]["declarations"][0];
    let name = core["name"].as_str().unwrap();
    let bound = &row["bindings"]["roots"][name];
    for field in ["dependencies", "axioms"] {
        let inventory = &report["audit"]["inventories"]["first"][name][field];
        assert!(inventory.is_array());
        assert_eq!(&bound[field], inventory);
        assert_eq!(
            inventory,
            &report["audit"]["inventories"]["second"][name][field]
        );
    }
    for (binding, key) in [("type", "typeExpr"), ("body", "bodyExpr")] {
        assert_eq!(bound[binding], digest(&core[key]), "{name} {binding}");
    }
    assert_eq!(
        bound["instances"],
        digest(&json!([
            core["instances"],
            core["typeExpr"],
            core["bodyExpr"]
        ]))
    );
    assert_eq!(core["axioms"], bound["axioms"]);
    assert!(rows(&core["axioms"])
        .iter()
        .all(|a| POLICY.contains(&a.as_str().unwrap())));
    assert_eq!(
        report["first"]["result"]["declarations"],
        report["second"]["result"]["declarations"]
    );
    assert_eq!(
        report["first"]["request"]["params"]["code"],
        report["emission"]["code"]
    );
}

fn root(value: &Value) -> &Value {
    &document(value, MAIN)["report"]["first"]["result"]["declarations"][0]
}

fn premise(value: &Value, index: u64) {
    let graph = &root(value)["bodyExpr"];
    let nodes = rows(&graph["nodes"]);
    let mut term = &nodes[graph["root"].as_u64().unwrap() as usize];
    for name in ["P", "h", "k"] {
        assert_eq!(term["kind"], "lambda");
        assert_eq!(term["name"], name);
        term = &nodes[term["body"].as_u64().unwrap() as usize];
    }
    assert_eq!(term["kind"], "bvar");
    assert_eq!(term["index"], index);
}

fn pick(n: u64, reason: &str) -> String {
    let keyword = if n & 1 == 0 { "lemma" } else { "theorem" };
    format!("{keyword} pick{n}\nlet P : Prop\nassume h : P\nassume k : P\nshow P\nproof\nby {reason}\nend\n")
}

fn arithmetic(n: u64, ty: &str, op: &str) -> String {
    format!("theorem self{n}\nlet x : {ty}\nshow x {op} x = x {op} x\nproof\nby reflexivity\nend")
}

fn graph(n: u64, typ: &str, step: usize) -> BTreeMap<String, String> {
    let result = format!("import Bridge\ndefine result{n} : {typ} = shifted + 1");
    let second = if step >= 16 { "import Other\n" } else { "" };
    let name = if step >= 17 { "Seed.seed" } else { "seed" };
    let bridge = format!("import Seed\n{second}define shifted : {typ} = {name} + 1");
    let mut map = files([(MAIN, &result), (BRIDGE, &bridge)]);
    if !matches!(step, 11 | 18) {
        let value = if step >= 14 {
            format!("{n} + 1")
        } else {
            n.to_string()
        };
        let exported = if step == 12 { "hidden" } else { "seed" };
        map.insert(ENTRY.into(), format!("define {exported} : {typ} = {value}"));
    }
    if step >= 16 {
        map.insert("Other.lath".into(), format!("define seed : {typ} = {n}"));
    }
    map
}

fn check_graph(value: &Value, n: u64, typ: &str) {
    let graph = &value["graph"];
    assert_eq!(graph["complete"], true);
    assert_eq!(graph["verified"], false);
    assert_eq!(graph["instanceOwner"], "lath.catalog.v1");
    let linked = rows(&graph["modules"]);
    let main = linked.iter().find(|m| m["name"] == "Main").unwrap();
    let result = &main["declarations"][0];
    assert_eq!(result["id"], format!("Main.result{n}"));
    assert_eq!(result["dependencies"], json!(["Bridge.shifted"]));
    assert_eq!(result["closure"], json!(["Bridge.shifted", "Seed.seed"]));
    assert_eq!(result["type"], typ);
    for path in [MAIN, BRIDGE, ENTRY] {
        let doc = document(value, path);
        assert_eq!(doc["verified"], false);
        assert!(!rows(&doc["bindings"]["declarations"]).is_empty());
    }
    assert_eq!(
        document(value, MAIN)["bindings"]["imports"]["Bridge"],
        document(value, BRIDGE)["fingerprint"]
    );
    assert_eq!(
        document(value, BRIDGE)["bindings"]["imports"]["Seed"],
        document(value, ENTRY)["fingerprint"]
    );
}

const CASES: [(&str, &str, &str); 20] = [
    ("left", "verified", ""),
    ("anchor", "verified", ""),
    ("right", "verified", ""),
    ("remove", "verified", ""),
    ("unknown", "rejected", "scope.unbound"),
    ("moved", "rejected", "scope.unbound"),
    ("hole", "incomplete", "proof.hole"),
    ("axiom", "rejected", "axiom.unapproved"),
    ("policy", "rejected", "incremental.policy"),
    ("instance", "verified", ""),
    ("toolchain", "unavailable", "incremental.toolchain"),
    ("missing", "rejected", "module.missing"),
    ("unbound", "rejected", "module.unbound"),
    ("resolved", "incomplete", "incremental.link_only"),
    ("body", "incomplete", "incremental.link_only"),
    ("types", "incomplete", "incremental.link_only"),
    ("ambiguous", "rejected", "module.ambiguous"),
    ("qualified", "incomplete", "incremental.link_only"),
    ("delete", "rejected", "module.missing"),
    ("kernel", "rejected", "rejected"),
];

fn edit(round: usize, n: u64, step: usize) -> Snapshot {
    let first = pick(n, "h");
    let second = pick(n, "k");
    let independent =
        format!("lemma keep{n}\nlet Q : Prop\nassume p : Q\nshow Q\nproof\nby p\nend");
    let instance = arithmetic(
        n,
        if round.is_multiple_of(25) {
            "ℝ"
        } else {
            "ℕ"
        },
        if round.is_multiple_of(2) { "+" } else { "*" },
    );
    let mut snap = match step {
        0 => standalone(&first),
        1 | 2 => Snapshot::new(
            "Proofs",
            files([
                (MAIN, if step == 1 { &first } else { &second }),
                (KEEP, &independent),
            ]),
            BUDGET,
        ),
        3 => standalone(&second),
        4 => standalone(&pick(n, "missing")),
        5 => standalone(&format!(
            "-- α {n}\r\n{}",
            pick(n, "missing").replace('\n', "\r\n")
        )),
        6 => standalone(&pick(n, "?open")),
        7 | 8 => standalone(&format!("axiom forbidden{n}\nshow ⊥\nend\n{first}")),
        9 | 10 => standalone(&instance),
        11..=18 => Snapshot::new(
            "Proofs",
            graph(n, if step >= 15 { "ℝ" } else { "ℕ" }, step),
            BUDGET,
        ),
        19 => standalone(&format!(
            "theorem impossible{n}\nlet x, y : ℕ\nshow x = y\nproof\nby Lean Eq.refl x\nend"
        )),
        _ => unreachable!(),
    };
    if step == 8 {
        snap.policy.push(format!("forbidden{n}"));
    }
    if step == 10 {
        snap.toolchain.push_str("-changed");
    }
    snap
}

fn fingerprint(snapshot: &Snapshot, record: &Value) {
    let inputs = &record["inputs"];
    assert_eq!(record["fingerprint"], digest(inputs));
    assert_eq!(inputs["schema"], snapshot.schema);
    assert_eq!(inputs["project"], snapshot.project);
    assert_eq!(inputs["budget"], snapshot.budget);
    assert_eq!(inputs["policy"], json!(snapshot.policy));
    assert_eq!(inputs["toolchain"], snapshot.toolchain);
    let revisions = snapshot
        .sources
        .iter()
        .map(|(path, text)| (path, hash(text.as_bytes())))
        .collect::<BTreeMap<_, _>>();
    assert_eq!(inputs["revisions"], json!(revisions));
    let env = &inputs["environment"];
    assert_eq!(env["toolchain"]["lean"], LEAN.trim());
    assert_eq!(env["imports"]["count"], 1945);
    assert_eq!(
        env["imports"]["sha256"],
        "378fa31d37152d3a9162f532bd712522f869c58633eecc20521dd77b93ee79c8"
    );
    for (key, path) in [
        ("grammarSha256", "grammar.toml"),
        ("indexSha256", "theorem-index.json"),
    ] {
        let file = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../docs/specification")
            .join(path);
        assert_eq!(env[key], hash(&fs::read(file).unwrap()));
    }
    for (path, source) in &snapshot.sources {
        if rows(&record["documents"]).is_empty() {
            break;
        }
        let row = document(record, path);
        assert_eq!(row["revision"], hash(source.as_bytes()));
        assert_eq!(row["fingerprint"], digest(&row["bindings"]));
        if row["verified"] == true {
            checked_evidence(row, source);
        }
    }
    if record["verified"] == true {
        assert!(!snapshot.sources.is_empty());
        assert_eq!(rows(&record["documents"]).len(), snapshot.sources.len());
        assert!(rows(&record["documents"])
            .iter()
            .all(|d| d["verified"] == true));
    }
}

fn trace(session: &mut Session, clean: &mut Session) {
    let mut random = SEED;
    let mut seen = BTreeSet::new();
    let mut seen_snapshots = BTreeSet::new();
    let mut previous = BTreeMap::<String, String>::new();
    let mut retained = BTreeMap::<String, Value>::new();
    let mut last_request = 0;
    let mut counts = [0usize; 4];
    for round in 0usize..50 {
        random = random
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let n = 1000 + ((random >> 32) % 800_000) * 50 + round as u64;
        let mut offset = 0;
        let mut graph_key = Value::Null;
        for (step, (name, state, code)) in CASES.iter().copied().enumerate() {
            let ordinal = round * CASES.len() + step;
            let label = format!("seed {SEED:x}, edit {ordinal} ({name})");
            let snapshot = edit(round, n, step);
            let input = digest(&json!([
                snapshot.project,
                snapshot.sources,
                snapshot.budget,
                snapshot.toolchain,
                snapshot.policy,
                snapshot.schema
            ]));
            assert!(
                seen_snapshots.insert(input.clone()),
                "duplicate snapshot {label}"
            );
            let current = session.check(&snapshot);
            let serial = clean.clean(&snapshot);
            expect(&current, state, code, &label);
            expect(&serial, state, code, &label);
            fingerprint(&snapshot, &current);
            let generation = current["generation"].as_u64().unwrap();
            assert_eq!(generation, ordinal as u64 + 1);
            assert!(
                seen.insert(current["fingerprint"].as_str().unwrap().to_string()),
                "{label}"
            );
            let reuse = match step {
                1 | 3 => vec![MAIN],
                2 => vec![KEEP],
                _ => vec![],
            };
            let removed = previous
                .keys()
                .filter(|key| !reuse.contains(&key.as_str()))
                .collect::<Vec<_>>();
            assert_eq!(current["invalidated"], json!(removed), "{label}");
            assert_eq!(current["reused"], json!(reuse), "{label}");
            for path in &reuse {
                assert_eq!(previous[*path], snapshot.sources[*path]);
                assert_eq!(
                    document(&current, path)["report"]["first"]["request"]["id"],
                    retained[*path]
                );
            }
            retained.clear();
            for doc in rows(&current["documents"]) {
                if doc["verified"] == true {
                    retained.insert(
                        doc["path"].as_str().unwrap().to_string(),
                        doc["report"]["first"]["request"]["id"].clone(),
                    );
                }
            }
            // No reply from a previous clean check may act as its own oracle.
            for row in rows(&serial["documents"]) {
                let report = &row["report"];
                if !report["first"].is_null() {
                    let id = report["baseline"]["original"]["request"]["id"]
                        .as_u64()
                        .unwrap();
                    assert!(id > last_request, "{label}: non-fresh serial baseline");
                    last_request = report["second"]["request"]["id"].as_u64().unwrap();
                    assert!(last_request > id);
                }
            }
            match step {
                0..=3 => premise(&current, u64::from(step < 2)),
                4 | 5 => {
                    let d = rows(&current["diagnostics"])
                        .iter()
                        .find(|d| d["code"] == code)
                        .unwrap();
                    assert_eq!(d["path"], MAIN);
                    let [start, end]: [usize; 2] =
                        serde_json::from_value(d["span"].clone()).unwrap();
                    assert_eq!(&snapshot.sources[MAIN][start..end], "missing");
                    if step == 5 {
                        assert!(start > offset);
                    } else {
                        offset = start;
                    }
                }
                9 => {
                    let decl = root(&current);
                    assert!(!rows(&decl["instances"]["typeExpr"]).is_empty());
                    let op = if round.is_multiple_of(2) {
                        "HAdd.hAdd"
                    } else {
                        "HMul.hMul"
                    };
                    assert!(rows(&decl["dependencies"]).contains(&json!(op)));
                    let typ = if round.is_multiple_of(25) {
                        "Real"
                    } else {
                        "Nat"
                    };
                    assert!(rows(&decl["dependencies"]).contains(&json!(typ)));
                }
                13..=15 | 17 => {
                    check_graph(&current, n, if step >= 15 { "ℝ" } else { "ℕ" });
                    let next = &document(&current, MAIN)["fingerprint"];
                    assert_ne!(next, &graph_key, "{label}: stale transitive binding");
                    if step == 14 {
                        assert_eq!(previous[MAIN], snapshot.sources[MAIN]);
                    }
                    graph_key = next.clone();
                }
                19 => {
                    let failure = &document(&current, MAIN)["report"];
                    assert_eq!(failure["first"]["result"]["status"], "rejected");
                    assert_eq!(failure["second"]["result"]["status"], "rejected");
                    assert_eq!(failure["audit"]["audited"], false);
                }
                _ => (),
            }
            counts[match state {
                "verified" => 0,
                "incomplete" => 1,
                "rejected" => 2,
                "unavailable" => 3,
                _ => unreachable!(),
            }] += 1;
            equal_records(current, serial, &label);
            previous = snapshot.sources;
            println!(
                "A03 edit {ordinal} {n} {name} {state} {} {input}",
                reuse.len()
            );
        }
    }
    assert_eq!(counts, [250, 250, 450, 50]);
    assert_eq!(seen.len(), 1000);
    println!("A03 total 1000 250 250 450 50");
}

fn stale(v: &Value, code: &str) {
    expect(v, "unavailable", code, "ticket");
    for key in ["documents", "reused"] {
        assert_eq!(v[key], json!([]));
    }
}

fn tickets(session: &mut Session, clean: &mut Session) {
    let source = pick(55, "h");
    let a = standalone(&source);
    let b = standalone(&pick(55, "k"));
    let token = session.begin(&a);
    token.clone().cancel();
    stale(&session.check_at(&a, &token), "incremental.cancelled");
    let token = session.begin(&a);
    token.clone().supersede();
    stale(&session.check_at(&a, &token), "incremental.stale");
    let token = session.begin(&a);
    stale(&session.check_at(&b, &token), "incremental.stale");
    stale(&session.check_at(&a, &token), "incremental.stale");
    let old = session.begin(&a);
    let current = session.begin(&b);
    stale(&session.check_at(&a, &old), "incremental.stale");
    let mut result = session.check_at(&b, &current);
    premise(&result, 0);
    expect(&result, "verified", "", "replacement");
    // The public record is mutable data, separate from the private cache.
    let expected = result["documents"][0]["report"]["first"]["request"]["id"].clone();
    let report = &mut result["documents"][0]["report"];
    report["audit"] = Value::Null;
    report["first"]["result"]["closure"] = json!([]);
    report["second"]["result"]["declarations"][0]["bodyExpr"] = Value::Null;
    report["verified"] = json!(false);
    let hit = session.check(&b);
    assert_eq!(hit["reused"], json!([MAIN]));
    assert_eq!(
        document(&hit, MAIN)["report"]["first"]["request"]["id"],
        expected
    );
    checked_evidence(document(&hit, MAIN), &b.sources[MAIN]);
    equal_records(hit, clean.clean(&b), "independent cache copy");
    println!("A03 ticket isolated_copy");
    let replay = session.begin(&b);
    let again = session.check_at(&b, &replay);
    expect(&again, "verified", "", "fresh request");
    stale(&session.check_at(&b, &replay), "incremental.stale");
    println!("A03 ticket cancellation superseded revision replacement duplicate");
    for (name, state, code) in [
        ("schema", "unavailable", "incremental.schema"),
        ("budget", "rejected", "incremental.budget"),
        ("policy", "rejected", "incremental.policy"),
        ("toolchain", "unavailable", "incremental.toolchain"),
        ("project", "rejected", "incremental.project"),
        ("empty", "rejected", "module.empty"),
        ("syntax", "rejected", "syntax.invalid"),
        ("cycle", "rejected", "module.cycle"),
    ] {
        let mut snap = b.clone();
        match name {
            "schema" => snap.schema = 2,
            "budget" => snap.budget = 4097,
            "policy" => snap.policy.clear(),
            "toolchain" => snap.toolchain.push_str("-unknown"),
            "project" => snap.project.clear(),
            "empty" => snap.sources.clear(),
            "syntax" => snap.sources = files([(MAIN, "lemma unfinished")]),
            "cycle" => {
                snap.sources = files([
                    (MAIN, "import Seed\ndefine one : ℕ = 1"),
                    (ENTRY, "import Main\ndefine two : ℕ = 2"),
                ])
            }
            _ => unreachable!(),
        }
        let bad = session.check(&snap);
        expect(&bad, state, code, name);
        assert_eq!(bad["reused"], json!([]));
        equal_records(bad, clean.clean(&snap), name);
        let rebuilt = session.check(&b);
        expect(&rebuilt, "verified", "", "recover");
        assert_eq!(rebuilt["reused"], json!([]));
        equal_records(rebuilt, clean.clean(&b), "recover");
        println!("A03 ticket {name} {state} recover");
    }
    let mut next = b.clone();
    for (name, update) in [("project-switch", true), ("budget-switch", false)] {
        if update {
            next.project = "Other".to_owned();
        } else {
            next.budget = 32;
        }
        let rebuilt = session.check(&next);
        expect(&rebuilt, "verified", "", name);
        assert_eq!(rebuilt["reused"], json!([]));
        equal_records(rebuilt, clean.clean(&next), name);
        println!("A03 ticket {name}");
    }
    let mut previous = Value::Null;
    for (ty, constant) in [("ℕ", "Nat"), ("ℝ", "Real")] {
        let snap = standalone(&arithmetic(77, ty, "+"));
        let record = session.check(&snap);
        expect(&record, "verified", "", "same name with new instance");
        assert_eq!(record["reused"], json!([]));
        fingerprint(&snap, &record);
        let declaration = root(&record);
        assert!(!rows(&declaration["instances"]["typeExpr"]).is_empty());
        for name in [constant, "HAdd.hAdd"] {
            assert!(rows(&declaration["dependencies"]).contains(&json!(name)));
        }
        let instance = &document(&record, MAIN)["bindings"]["roots"]["self77"]["instances"];
        assert!(instance.is_string());
        assert_ne!(instance, &previous);
        previous = instance.clone();
        equal_records(record, clean.clean(&snap), "instance revision");
    }
    println!("A03 ticket instance_switch");
    let mut prior: Option<Value> = None;
    for n in [3, 4] {
        let snap = standalone(&format!("define seed : ℕ = {n}\ndefine copy : ℕ = seed\n"));
        let record = session.check(&snap);
        expect(&record, "verified", "", "local dependency edit");
        let row = document(&record, MAIN);
        let root = &row["bindings"]["roots"]["copy"];
        assert!(rows(&root["dependencies"]).contains(&json!("seed")));
        assert_eq!(root["inputs"], row["bindings"]["inputs"]);
        if let Some(old) = prior {
            assert_eq!(root["body"], old["body"]);
            assert_ne!(root["fingerprint"], old["fingerprint"]);
        }
        prior = Some(root.clone());
        equal_records(record, clean.clean(&snap), "local dependency edit");
    }
    println!("A03 ticket changed_dependency");
    for item in ["cite Missing", "bibliography sources"] {
        let snap = standalone(&format!("{item}\ndefine one : ℕ = 1\n"));
        let record = session.check(&snap);
        expect(
            &record,
            "incomplete",
            "incremental.paper",
            "unresolved paper resource",
        );
        assert_eq!(record["documents"], json!([]));
        assert_eq!(record["diagnostics"][0]["offset"], 0);
        equal_records(record, clean.clean(&snap), "unresolved paper resource");
    }
    println!("A03 ticket paper");
    let mut linked = Snapshot::new("Proofs", graph(11, "ℕ", 13), BUDGET);
    for hit in [false, true] {
        let value = session.check(&linked);
        check_graph(&value, 11, "ℕ");
        assert_eq!(rows(&value["reused"]).len(), if hit { 3 } else { 0 });
        equal_records(value, clean.clean(&linked), "linked replay");
    }
    linked.sources.remove(ENTRY);
    let failed = session.check(&linked);
    expect(
        &failed,
        "rejected",
        "module.missing",
        "removed a cached import",
    );
    assert!(rows(&failed["reused"]).is_empty());
    assert!(rows(&failed["documents"]).is_empty());
    equal_records(failed, clean.clean(&linked), "removed a cached import");
    println!("A03 ticket linked_reuse deletion");
}

struct Project(PathBuf);
impl Project {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("lath-a03-{}-{name}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let project = Self(dir);
        let middle = project.0.join("vendor/Middle");
        let base = middle.join("vendor/Base");
        fs::create_dir_all(&base).unwrap();
        for (dir, name, dependency) in [
            (&project.0, "Study", Some("Middle")),
            (&middle, "Middle", Some("Base")),
            (&base, "Base", None),
        ] {
            let mut text =
                format!("schema = 1\n[package]\nname = \"{name}\"\nversion = \"1.0.0\"\n");
            if let Some(dep) = dependency {
                text += &format!(
                    "[dependencies]\n{dep} = {{ path = \"vendor/{dep}\", version = \"1.0.0\" }}\n"
                );
            }
            fs::write(dir.join("lath.toml"), text).unwrap();
        }
        fs::write(
            project.0.join("Result.lath"),
            "import Middle.Bridge\ndefine result : ℕ = Middle.Bridge.shifted + 1",
        )
        .unwrap();
        fs::write(
            middle.join(BRIDGE),
            "import Base.Seed\ndefine shifted : ℕ = Base.Seed.seed + 1",
        )
        .unwrap();
        fs::write(base.join(ENTRY), "define seed : ℕ = 1").unwrap();
        project
    }
}
impl Drop for Project {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn project_checks(session: &mut Session, clean: &mut Session) {
    let project = Project::new("original");
    let relocated = Project::new("relocated");
    let root = &project.0;
    let file = root.join("vendor/Middle/vendor/Base/Seed.lath");
    let mut original = Value::Null;
    let mut lock = vec![];
    for label in ["initial", "unchanged", "modified", "renewed", "deleted"] {
        match label {
            "initial" | "renewed" => {
                packages::build(root, true).unwrap();
                let bytes = fs::read(root.join("lath.lock")).unwrap();
                assert_ne!(lock, bytes);
                lock = bytes;
            }
            "modified" => fs::write(&file, "define seed : ℕ = 2").unwrap(),
            "deleted" => fs::remove_file(&file).unwrap(),
            "unchanged" => fs::write(relocated.0.join("lath.lock"), &lock).unwrap(),
            _ => unreachable!(),
        }
        let reply = session.project(root, BUDGET);
        let alternative = if label == "unchanged" {
            &relocated.0
        } else {
            root
        };
        let reference = clean.clean_project(alternative, BUDGET);
        assert_eq!(fs::read(alternative.join("lath.lock")).unwrap(), lock);
        assert_eq!(fs::read(root.join("lath.lock")).unwrap(), lock);
        if matches!(label, "modified" | "deleted") {
            expect(&reply, "rejected", "package.lock_mismatch", label);
            assert_eq!(reply.get("fingerprint"), Some(&Value::Null), "{label}");
            assert_eq!(reply.get("project"), Some(&Value::Null), "{label}");
            assert_eq!(
                reply["inputs"].get("project"),
                Some(&Value::Null),
                "{label}"
            );
            assert!(rows(&reply["documents"]).is_empty());
            assert!(rows(&reply["reused"]).is_empty());
            assert!(reply["graph"].is_null());
        } else {
            expect(&reply, "incomplete", "incremental.link_only", label);
            assert_eq!(reply["inputs"]["mode"], "package");
            let graph = &reply["graph"];
            assert_eq!(
                reply["project"],
                hash(&fs::read(root.join("lath.toml")).unwrap())
            );
            assert_eq!(reply["inputs"]["project"], reply["project"]);
            assert_eq!(graph["lockSha256"], hash(&lock));
            assert_eq!(reply["inputs"]["lockSha256"], graph["lockSha256"]);
            assert_eq!(reply["inputs"]["snapshot"], graph["snapshot"]);
            assert_eq!(reply["fingerprint"], digest(&reply["inputs"]));
            assert_eq!(graph["proofState"], "unchecked");
            assert_eq!(
                graph["order"],
                json!(["Base.Seed", "Middle.Bridge", "Study.Result"])
            );
            let row = &graph["modules"][2]["declarations"][0];
            assert_eq!(
                row["closure"],
                json!(["Base.Seed.seed", "Middle.Bridge.shifted"])
            );
            assert_eq!(row["dependencies"], json!(["Middle.Bridge.shifted"]));
            let current = &document(&reply, "Result.lath")["fingerprint"];
            assert!(current.is_string());
            match label {
                "initial" => original = current.clone(),
                "unchanged" => {
                    assert_eq!(current, &original);
                    // The clean reference resolves the same bytes in a
                    // different checkout. Neither identity includes host paths.
                    assert_ne!(root, alternative);
                    assert_eq!(reply["project"], reference["project"]);
                    assert_eq!(reply["fingerprint"], reference["fingerprint"]);
                    assert_eq!(reply["reused"], json!([]));
                }
                "renewed" => {
                    assert_ne!(current, &original);
                    assert_eq!(reply["reused"], json!([]));
                }
                _ => unreachable!(),
            }
        }
        equal_records(reply, reference, label);
        println!("A03 package {label}");
    }
}

#[test]
fn serial_equivalence() {
    // Each owns a distinct worker. Reuse imports, never command state.
    let mut session = Session::start(Duration::from_secs(180)).unwrap();
    let mut clean = Session::start(Duration::from_secs(180)).unwrap();
    trace(&mut session, &mut clean);
}

#[test]
fn ticket_and_package_controls() {
    let mut session = Session::start(Duration::from_secs(180)).unwrap();
    let mut clean = Session::start(Duration::from_secs(180)).unwrap();
    tickets(&mut session, &mut clean);
    project_checks(&mut session, &mut clean);
    session.shutdown();
    stale(
        &session.check(&standalone(&pick(95, "k"))),
        "incremental.closed",
    );
    println!("A03 ticket closed");
}
