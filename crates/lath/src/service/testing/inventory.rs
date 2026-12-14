//! Inventory, stable comparisons and readable receipts for the same run.
use super::{items, json, missing, sha256, BTreeSet, Call, Fault, Value};

pub(super) struct Case {
    pub id: String,
    pub class: String,
    pub input: Value,
    file: String,
    file_digest: String,
    input_digest: String,
}

impl Case {
    pub fn parse(mut row: Value, path: &str, file_digest: &str) -> Result<Self, Fault> {
        let invalid = || Fault::new("test.invalid", format!("Invalid case in {path}"));
        let input_digest = sha256(row.to_string().as_bytes());
        let fields = row.as_object_mut().ok_or_else(invalid)?;
        let Some(Value::String(id)) = fields.remove("id") else {
            return Err(invalid());
        };
        let Some(Value::String(class)) = fields.remove("class") else {
            return Err(invalid());
        };
        if id.trim().is_empty()
            || id.trim() != id
            || id.len() > 512
            || id.chars().any(char::is_control)
        {
            return Err(invalid());
        }
        if fields.contains_key("skip") || fields.contains_key("skipped") {
            return Err(Fault::new("test.skipped", format!("Cannot skip test {id}")));
        }
        Ok(Self {
            id,
            class,
            input: row,
            file: path.to_owned(),
            file_digest: file_digest.to_owned(),
            input_digest,
        })
    }

    pub fn derived(name: &str, path: &str, receipt: &Value) -> Result<Self, Fault> {
        let revision = receipt["revisions"][path].as_str().ok_or_else(missing)?;
        let input = json!({"declaration":name,"revision":revision});
        Ok(Self {
            id: name.to_owned(),
            class: "proof".to_owned(),
            file: path.to_owned(),
            file_digest: revision.to_owned(),
            input_digest: sha256(input.to_string().as_bytes()),
            input,
        })
    }
}

// Only a protocol nonce and elapsed measurements may vary. Never strip
// declaration IDs, terms, seeds or any failed comparison from this digest.
fn canonical(value: &mut Value) {
    match value {
        Value::Array(rows) => rows.iter_mut().for_each(canonical),
        Value::Object(fields) => {
            if fields.get("version") == Some(&json!(2))
                && fields.get("method").is_some_and(Value::is_string)
                && fields.get("params").is_some_and(Value::is_object)
                && fields.get("id").is_some_and(Value::is_u64)
            {
                fields.remove("id");
            }
            // User declarations (including one named timingsNs) can be keys
            // in the same graph. Identify the two timing records by schema.
            let measured = fields.get("workload").and_then(Value::as_str)
                == Some("completion.inspect")
                && fields
                    .get("timingsNs")
                    .and_then(Value::as_array)
                    .is_some_and(|v| !v.is_empty() && v.iter().all(Value::is_u64));
            // An early audit can fail before it has a declaration array.
            // The worker then supplies the failure status and diagnostics.
            let early_failure = matches!(
                fields.get("status").and_then(Value::as_str),
                Some("audit_failed" | "rejected")
            ) && !fields.contains_key("declarations")
                && fields
                    .get("diagnostics")
                    .and_then(Value::as_array)
                    .is_some_and(|errors| !errors.is_empty());
            let lean = fields.get("status").is_some_and(Value::is_string)
                && (fields.get("declarations").is_some_and(Value::is_array) || early_failure)
                && fields
                    .get("timingsNs")
                    .and_then(Value::as_object)
                    .is_some_and(|t| {
                        t.len() == 3
                            && ["elaboration", "audit", "search"]
                                .iter()
                                .all(|&k| t.get(k).is_some_and(Value::is_u64))
                    });
            if measured || lean {
                fields.remove("timingsNs");
            }
            fields.values_mut().for_each(canonical);
        }
        _ => (),
    }
}

pub(super) fn digest(record: &Value) -> String {
    let mut stable = record.clone();
    canonical(&mut stable);
    sha256(stable.to_string().as_bytes())
}

pub(super) struct Run {
    revision: Value,
    cases: Vec<Value>,
    issues: Vec<Value>,
    seen: BTreeSet<String>,
    exit: u8,
}

impl Run {
    pub fn new(call: &Call) -> Self {
        let revision = if call.unit.is_empty() {
            &call.receipt["snapshot"]
        } else {
            &call.receipt["revisions"][&call.unit]
        };
        Self {
            revision: revision.clone(),
            cases: vec![],
            issues: vec![],
            seen: BTreeSet::new(),
            exit: 0,
        }
    }

    pub fn record(&mut self, case: Case, observation: Result<Value, Fault>) -> Result<(), Fault> {
        if case.id.is_empty() || !self.seen.insert(case.id.clone()) {
            return Err(Fault::new(
                "test.duplicate",
                "Empty or duplicate case identity",
            ));
        }
        let (mut row, exit, code, message) = match observation {
            Ok(row) => {
                if !row["passed"].is_boolean()
                    || row["expected"].is_null()
                    || row["observed"].is_null()
                    || row["evidence"].is_null()
                    || !row["diagnostics"].is_array()
                {
                    return Err(missing());
                }
                if row["unavailable"] == true {
                    (
                        row,
                        3,
                        "test.unavailable".to_owned(),
                        "Required evidence unavailable".to_owned(),
                    )
                } else if row["passed"] == true {
                    (row, 0, String::new(), String::new())
                } else {
                    (
                        row,
                        1,
                        "test.failed".to_owned(),
                        "Observation differs from expectation".to_owned(),
                    )
                }
            }
            Err(f) => (
                json!({"passed":false,"expected":null,"observed":null,
                    "evidence":{"error":{"code":f.code,"message":f.message}},"diagnostics":[]}),
                f.exit,
                f.code,
                f.message,
            ),
        };
        self.exit = self.exit.max(exit);
        if exit != 0 {
            self.issues.push(
                json!({"code":code,"file":case.file,"message":format!("{} — {message}",case.id),
                "severity":"error","span":null,"evidence":{"case":case.id}}),
            );
        }
        row["status"] = json!(match exit {
            0 => "passed",
            1 => "failed",
            2 => "invalid",
            _ => "unavailable",
        });
        row["verified"] = json!(false);
        row["exitCode"] = json!(exit);
        row["id"] = json!(case.id);
        row["class"] = json!(case.class);
        row["file"] = json!(case.file);
        row["fileSha256"] = json!(case.file_digest);
        row["inputSha256"] = json!(case.input_digest);
        row["input"] = case.input;
        row["evidenceSha256"] = json!(digest(&row["evidence"]));
        self.cases.push(row);
        Ok(())
    }

    pub fn finish(self) -> Result<Value, Fault> {
        if self.cases.is_empty() {
            return Err(Fault::new("test.empty", "No mathematical tests selected"));
        }
        let mut result = json!({"version":1,"revision":self.revision,"verified":false,
            "state":match self.exit{0=>"passed",1=>"failed",2=>"invalid",_=>"unavailable"},
            "exitCode":self.exit,"count":self.seen.len(),"diagnostics":self.issues});
        result["cases"] = Value::Array(self.cases);
        Ok(result)
    }
}

// Recompute the input identity from the request receipt. A discarded
// document or a case from another file cannot be a successful observation.
fn bound(call: &Call, row: &Value) -> bool {
    let Some(file) = row["file"].as_str() else {
        return false;
    };
    let receipt = &call.receipt;
    let mut input = row["input"].clone();
    let Some(fields) = input.as_object_mut() else {
        return false;
    };
    let declared = receipt["settings"]["testCases"].as_array();
    let pin = if let Some(paths) = declared {
        if !paths.contains(&row["file"])
            || fields.insert("id".to_owned(), row["id"].clone()).is_some()
            || fields
                .insert("class".to_owned(), row["class"].clone())
                .is_some()
        {
            return false;
        }
        &receipt["inputs"][file]
    } else {
        let revision = &receipt["revisions"][file];
        if row["class"] != "proof" || input != json!({"declaration":row["id"],"revision":revision})
        {
            return false;
        }
        revision
    };
    pin.is_string()
        && row["fileSha256"] == *pin
        && row["inputSha256"] == sha256(input.to_string().as_bytes())
}

pub(in crate::service) fn classify(call: &Call, result: &Value) -> u8 {
    let rows = items(&result["cases"]);
    let mut ids = BTreeSet::new();
    let mut exit = 0;
    let document = result.get("document").map(digest);
    let standalone = match call.receipt["mode"].as_str() {
        Some("standalone") => true,
        Some("project") => false,
        _ => return 3,
    };
    if standalone != document.is_some()
        || (standalone && !result["document"].is_object())
        || rows.is_empty()
        || result["count"] != rows.len()
        || result["verified"] != false
        || !result["diagnostics"].is_array()
    {
        return 3;
    }
    for row in rows {
        let Some(id) = row["id"].as_str() else {
            return 3;
        };
        if id.trim().is_empty()
            || !ids.insert(id)
            || !bound(call, row)
            || !row["class"].is_string()
            || !row["diagnostics"].is_array()
            || row["evidence"].get("documentSha256").is_some() != standalone
            || document
                .as_ref()
                .is_some_and(|d| row["evidence"]["documentSha256"] != *d)
            || row["verified"] != false
            || row["evidence"].is_null()
            || row["evidenceSha256"] != digest(&row["evidence"])
        {
            return 3;
        }
        let code = match row["status"].as_str() {
            Some("passed")
                if row["passed"] == true
                    && row["unavailable"] != true
                    && !row["expected"].is_null()
                    && !row["observed"].is_null() =>
            {
                0
            }
            Some("failed") if row["passed"] == false => 1,
            Some("invalid") if row["passed"] == false => 2,
            _ => return 3,
        };
        if row["exitCode"] != code {
            return 3;
        }
        exit = exit.max(code);
    }
    let state = ["passed", "failed", "invalid"][exit as usize];
    if result["exitCode"] != exit
        || result["state"] != state
        || (exit == 0) != items(&result["diagnostics"]).is_empty()
    {
        return 3;
    }
    exit
}

pub(in crate::service) fn print(reply: &Value) {
    let result = &reply["result"];
    for row in items(&result["cases"]) {
        println!(
            "{}\t{}\t{}\t{}",
            row["status"].as_str().unwrap_or("unavailable"),
            row["class"],
            row["id"],
            row
        );
    }
    if let Some(document) = result.get("document") {
        println!("document\t{document}");
    }
    for issue in items(&reply["diagnostics"]) {
        println!("diagnostic\t{issue}");
    }
    println!(
        "summary\t{}\t{}\t{}",
        reply["exitCode"],
        items(&result["cases"]).len(),
        reply["snapshot"]
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digest_preserves_authored_names() {
        let mut report = json!({"request":{"version":2,"method":"verify","params":{},"id":4},
            "result":{"status":"accepted","declarations":[],"timingsNs":{"elaboration":5,"audit":1,"search":0}},
            "dependencies":{"timingsNs":{"axioms":[],"dependencies":[]}}});
        let first = digest(&report);
        report["request"]["id"] = json!(12);
        report["result"]["timingsNs"]["audit"] = json!(999);
        assert_eq!(first, digest(&report));
        let mut early = json!({"status":"audit_failed",
            "diagnostics":[{"severity":"error","message":"Missing declaration sample"}],
            "timingsNs":{"elaboration":1,"audit":2,"search":0}});
        let earlier = digest(&early);
        early["timingsNs"]["audit"] = json!(90);
        assert_eq!(earlier, digest(&early));
        early["diagnostics"][0]["message"] = json!("Expected a local, safe declaration sample");
        assert_ne!(earlier, digest(&early));
        report["dependencies"]["timingsNs"]["axioms"] = json!(["unapproved"]);
        assert_ne!(first, digest(&report));
        assert_ne!(
            digest(&json!({"timingsNs":[1]})),
            digest(&json!({"timingsNs":[2]}))
        );
    }

    #[test]
    fn reject_incomplete_results() {
        let mut call = Call {
            receipt: json!({"snapshot":"a".repeat(64),"mode":"project",
                "settings":{"testCases":["test.json"]},"inputs":{"test.json":"b".repeat(64)}}),
            ..Call::default()
        };
        let mut run = Run::new(&call);
        let row = Case::parse(
            json!({"id":"sample","class":"proof","names":["sample"]}),
            "test.json",
            &"b".repeat(64),
        )
        .unwrap();
        run.record(row,Ok(json!({"passed":true,"expected":{"names":["sample"]},"observed":{"names":["sample"]},
            "evidence":{"checked":true},"diagnostics":[]}))).unwrap();
        let result = run.finish().unwrap();
        assert_eq!(classify(&call, &result), 0);
        for key in [
            "class",
            "status",
            "input",
            "id",
            "observed",
            "expected",
            "passed",
            "evidence",
            "evidenceSha256",
            "exitCode",
            "diagnostics",
            "verified",
            "file",
            "fileSha256",
            "inputSha256",
        ] {
            let mut broken = result.clone();
            broken["cases"][0].as_object_mut().unwrap().remove(key);
            assert_eq!(classify(&call, &broken), 3, "{key}");
        }
        let mut broken = result.clone();
        broken["cases"][0]["status"] = json!("skipped");
        assert_eq!(classify(&call, &broken), 3);
        broken["cases"][0] = result["cases"][0].clone();
        broken["cases"][0]["evidence"]["checked"] = json!(false);
        assert_eq!(classify(&call, &broken), 3);
        let mut broken = result.clone();
        broken["cases"][0]["unavailable"] = json!(true);
        assert_eq!(classify(&call, &broken), 3);
        let mut broken = result.clone();
        broken["cases"]
            .as_array_mut()
            .unwrap()
            .push(result["cases"][0].clone());
        broken["count"] = json!(2);
        assert_eq!(classify(&call, &broken), 3);
        for field in ["file", "class", "id", "inputSha256", "fileSha256"] {
            let mut altered = result.clone();
            altered["cases"][0][field] = json!("c".repeat(64));
            assert_eq!(classify(&call, &altered), 3);
        }

        call.unit = "Main.lath".into();
        call.receipt = json!({"mode":"standalone","revisions":{"Main.lath":"d".repeat(64)}});
        let mut run = Run::new(&call);
        let row = Case::derived("sample", &call.unit, &call.receipt).unwrap();
        let doc = json!({"unit":"Main.lath","state":"verified"});
        run.record(
            row,
            Ok(
                json!({"passed":true,"expected":{"name":"sample"},"observed":{"name":"sample"},
            "evidence":{"documentSha256":digest(&doc)},"diagnostics":[]}),
            ),
        )
        .unwrap();
        let mut standalone = run.finish().unwrap();
        assert_eq!(classify(&call, &standalone), 3);
        standalone["document"] = doc;
        assert_eq!(classify(&call, &standalone), 0);
        standalone["document"]["state"] = json!("rejected");
        assert_eq!(classify(&call, &standalone), 3);
    }
}
