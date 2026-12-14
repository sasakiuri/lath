//! Inert test inputs. No case can supply a command, checked result or proof verdict.
use super::super::{diagnostics, repair, Fault};
use crate::{closure, completion, conversion, settings::sha256, worker::Worker};
use serde::{de::DeserializeOwned, Deserialize};
use serde_json::{json, Value};
use std::{collections::BTreeSet, time::Instant};

const UNIT: &str = "Case.lath";

fn invalid(message: &str) -> Fault {
    Fault::new("test.invalid", message)
}

fn decode<T: DeserializeOwned>(case: &Value) -> Result<T, Fault> {
    if !case.is_object() {
        return Err(invalid("Expected a test object"));
    }
    serde_json::from_value(case.clone()).map_err(|e| invalid(&e.to_string()))
}

fn manuscript(source: &str) -> Result<(), Fault> {
    if source.trim().is_empty() || source.len() > 65536 {
        return Err(invalid(
            "Expected a nonempty manuscript of at most 65536 bytes",
        ));
    }
    Ok(())
}

fn declarations(names: &[String]) -> Result<(), Fault> {
    if names.is_empty()
        || names.iter().any(|s| s.trim().is_empty())
        || names.iter().collect::<BTreeSet<_>>().len() != names.len()
    {
        return Err(invalid("Expected distinct, nonempty declaration names"));
    }
    Ok(())
}

fn outcome(
    passed: bool,
    expected: Value,
    observed: Value,
    evidence: Value,
    unavailable: bool,
) -> Value {
    let mut result = json!({"passed":passed && !unavailable,"expected":expected,"observed":observed,
        "diagnostics":[]});
    result["evidence"] = evidence;
    if unavailable {
        result["unavailable"] = json!(true);
    }
    result
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Rejection {
    source: String,
    stage: String,
    code: String,
    span: [usize; 2],
}

fn rejection_case(case: &Value) -> Result<Rejection, Fault> {
    let case: Rejection = decode(case)?;
    manuscript(&case.source)?;
    let [a, b] = case.span;
    if case.source.get(a..b).is_none()
        || case.code.trim().is_empty()
        || !matches!(
            case.stage.as_str(),
            "parse" | "resolve" | "completion" | "verify"
        )
    {
        return Err(invalid(
            "Expected a rejection stage, code and UTF-8 byte range",
        ));
    }
    Ok(case)
}

// Lean supplies a group for each endpoint. Its child errors carry
// the original byte ranges. Preserve every error in the given order.
pub(super) fn diagnostic_inventory(report: &Value) -> Option<Vec<Value>> {
    let mut errors = vec![];
    for cause in report["diagnostics"].as_array()? {
        let nested = cause.get("diagnostics");
        let messages = match nested {
            Some(rows) => rows.as_array()?.as_slice(),
            None => std::slice::from_ref(cause),
        };
        let start = errors.len();
        for row in messages {
            match row.get("severity").and_then(Value::as_str) {
                Some("warning" | "information" | "info") => continue,
                Some("error") => (),
                None if nested.is_none() && row.get("severity").is_none() => (),
                _ => return None,
            }
            let span = if let Some(point) = row["offset"].as_u64().filter(|_| row["span"].is_null())
            {
                [point, point]
            } else {
                let [a, b] = row["span"].as_array()?.as_slice() else {
                    return None;
                };
                [a.as_u64()?, b.as_u64()?]
            };
            let code = row["code"]
                .as_str()
                .or_else(|| nested.is_some().then_some("proof.rejected"))?;
            errors.push(json!({"code":code,"span":span}));
        }
        if nested.is_some() && errors.len() == start {
            return None;
        }
    }
    Some(errors)
}

// The stage is determined by the first failing service, independently of
// the expected stage. Kernel messages carry the original source locations
// mapped by the emitter. Never use a warning as a rejection.
fn rejected(case: Rejection, mut report: Value, verified_stage: bool) -> Value {
    diagnostics::locate(&mut report, &case.source);
    let stage = if verified_stage {
        "verify"
    } else if report["resolution"]["diagnostics"][0]["code"] == "syntax.invalid" {
        "parse"
    } else if report["resolution"]["diagnostics"]
        .as_array()
        .is_some_and(|d| !d.is_empty())
    {
        "resolve"
    } else {
        "completion"
    };
    let expected = json!({"stage":case.stage,"code":case.code,"span":case.span});
    let mut errors = diagnostic_inventory(&report).unwrap_or_default();
    for error in &mut errors {
        error["stage"] = json!(stage);
    }
    let unavailable = report["state"] == "unavailable";
    let observed = if errors.len() == 1 {
        errors.remove(0)
    } else {
        json!({"stage":stage,"state":report["state"],"errors":errors})
    };
    let passed = observed == expected
        && report["verified"] == false
        && matches!(report["state"].as_str(), Some("rejected" | "incomplete"))
        && report["revision"] == sha256(case.source.as_bytes())
        && report["unit"] == UNIT;
    outcome(passed, expected, observed, report, unavailable)
}

pub(super) fn rejection(worker: &mut Worker, case: &Value, budget: u16) -> Result<Value, Fault> {
    let case = rejection_case(case)?;
    let local = completion::inspect(&case.source, UNIT, budget);
    if local["state"] == "pending" {
        let report = completion::verify(worker, &case.source, UNIT, budget);
        Ok(rejected(case, report, true))
    } else {
        Ok(rejected(case, local, false))
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct RoundTrip {
    source: String,
    language: String,
    expected_class: String,
    names: Vec<String>,
}

fn conversion_case(case: &Value) -> Result<RoundTrip, Fault> {
    let case: RoundTrip = decode(case)?;
    manuscript(&case.source)?;
    declarations(&case.names)?;
    if !matches!(case.language.as_str(), "lean" | "lath")
        || !matches!(case.expected_class.as_str(), "natural" | "structured")
    {
        return Err(invalid(
            "Expected a supported language and checked conversion class",
        ));
    }
    Ok(case)
}

fn column(rows: &Value, key: &str) -> Value {
    match rows.as_array() {
        Some(list) => Value::Array(list.iter().map(|r| r[key].clone()).collect()),
        None => Value::Null,
    }
}

fn endpoint(check: &Value, unit: &str, source: &str, core: &Value, inventory: &Value) -> bool {
    repair::audited(check, unit, source).is_ok()
        && check["audit"]["policy"]["additional"] == json!([])
        && check["audit"]["inventories"]["first"] == *inventory
        && ["first", "second"]
            .iter()
            .all(|&k| conversion::equivalent(core, &check[k]["result"]).is_ok())
}

// T03 supplies fresh, ordered replies. Bind the importer and both audited
// endpoints to this source, the retained typed intermediate and its closure.
fn correspondence(report: &Value, case: &RoundTrip, budget: u16) -> bool {
    let original = &report["original"];
    let from_lath = case.language == "lath";
    let unit = if from_lath { UNIT } else { "Case.lean" };
    let import = if from_lath {
        &report["import"]
    } else {
        original
    };
    let core = &import["evidence"]["result"];
    let low = &report["lowLevel"];
    let inventory = &low["inventories"];
    let Some(reconstructed) = report["reconstructed"].as_str() else {
        return false;
    };
    let Some(code) = report["presentation"]["code"]
        .as_str()
        .or_else(|| report["lean"].as_str())
    else {
        return false;
    };
    let Some(rows) = core["declarations"].as_array() else {
        return false;
    };
    let Some(layouts) = low["declarations"].as_array() else {
        return false;
    };
    if report["unit"] != unit
        || import["unit"] != unit
        || low["unit"] != unit
        || report["status"] != "converted"
        || report["converted"] != true
        || report["verified"] != true
        || report["dependsOnRetainedSource"] != false
        || report["language"] != case.language
        || conversion::recover(report).as_deref().ok() != Some(case.source.as_str())
        || report["reading"]["version"] != 1
        || report["reading"]["budget"] != budget
        || column(&report["reading"]["declarations"], "name")
            != column(&core["declarations"], "name")
        || import["status"] != "imported"
        || import["submitted"] != true
        || import["source"] != code
        || import["revision"] != sha256(code.as_bytes())
        || import["environment"] != report["environment"]
        || import["evidence"]["request"]["params"]["closure"] != 1
        || core["status"] != "accepted"
        || low["revision"] != import["revision"]
        || low["auxiliaryEvidence"] != core["auxiliaryEvidence"]
        || closure::inventories(core).as_ref().ok() != Some(inventory)
        || rows.len() != layouts.len()
        || !rows.iter().zip(layouts).all(|(row, layout)| {
            row.as_object().is_some_and(|fields| {
                fields
                    .iter()
                    .all(|(key, value)| layout.get(key) == Some(value))
            })
        })
    {
        return false;
    }
    let start = if from_lath {
        original["emission"]["code"] == report["lean"]
            && endpoint(original, unit, &case.source, core, inventory)
    } else {
        report["lath"] == reconstructed && report["lean"] == case.source
    };
    start && endpoint(&report["replay"], unit, reconstructed, core, inventory)
}

pub(super) fn round_trip(worker: &mut Worker, case: &Value, budget: u16) -> Result<Value, Fault> {
    let case = conversion_case(case)?;
    let report = if case.language == "lean" {
        conversion::natural::from_lean(worker, &case.source, "Case.lean", budget)
    } else {
        conversion::natural::from_lath(worker, &case.source, UNIT, budget)
    };
    let agreement = correspondence(&report, &case, budget);
    let unavailable =
        report["status"] == "unavailable" || (report["status"] == "converted" && !agreement);
    let expected = json!({"class":case.expected_class,"names":case.names,"agreement":true,
        "fidelity":{"bytes":"archived","comments":"archived","proofStructure":"checked",
            "naturalWording":case.expected_class=="natural"}});
    let observed = json!({"class":report["class"],"names":column(&report["lowLevel"]["declarations"],"name"),
        "agreement":agreement,"fidelity":report["fidelity"]});
    Ok(outcome(
        expected == observed,
        expected,
        observed,
        report,
        unavailable,
    ))
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Performance {
    source: String,
    samples: u16,
    max_ns: u64,
    names: Vec<String>,
    terms: Vec<String>,
}

fn workload(case: &Value) -> Result<Performance, Fault> {
    let case: Performance = decode(case)?;
    manuscript(&case.source)?;
    declarations(&case.names)?;
    if !(1..=100).contains(&case.samples)
        || !(1..=60_000_000_000).contains(&case.max_ns)
        || case.terms.is_empty()
        || case.terms.iter().any(|t| t.trim().is_empty())
    {
        return Err(invalid(
            "Expected proof terms, 1..100 samples and 1..60000000000 ns per sample",
        ));
    }
    Ok(case)
}

// Measure only fresh local completion. Check every result against the
// supplied inventory, never against the first sample. Store identical raw
// outputs once and identify each sample's output by its content digest.
fn measure(
    case: Performance,
    budget: u16,
    mut sample: impl FnMut(&str, u16) -> (Value, u64),
) -> Value {
    let revision = sha256(case.source.as_bytes());
    let names = json!(case.names);
    let terms = json!(case.terms);
    let mut timings = vec![];
    let mut samples = vec![];
    let mut outputs = serde_json::Map::new();
    let mut observed = json!({"samples":case.samples,"verified":false});
    let mut unavailable = false;
    let mut correct = true;
    let mut within = true;
    for i in 0..case.samples {
        let (output, ns) = sample(&case.source, budget);
        let view = &output["completion"];
        let actual_names = column(&view["declarations"], "name");
        let actual_terms = column(&view["entries"], "term");
        let ok = output["state"] == "pending"
            && output["verified"] == false
            && output["unit"] == UNIT
            && output["revision"] == revision
            && output["diagnostics"] == json!([])
            && output["resolution"]["complete"] == true
            && output["emission"]["names"] == names
            && view["budget"] == budget
            && actual_names == names
            && actual_terms == terms
            && view["entries"].as_array().is_some_and(|rows| {
                rows.iter()
                    .all(|r| r["status"] == "candidate" && r["residual"].is_null())
            });
        if i == 0 || (correct && !ok) {
            observed["names"] = actual_names;
            observed["terms"] = actual_terms;
        }
        let key = sha256(output.to_string().as_bytes());
        unavailable |= output["state"] == "unavailable";
        correct &= ok;
        within &= ns <= case.max_ns;
        timings.push(ns);
        samples.push(json!({"index":i,"output":key,"correct":ok,"withinBudget":ns<=case.max_ns}));
        outputs.entry(key).or_insert(output);
    }
    let expected = json!({"samples":case.samples,"maxNs":case.max_ns,"names":names,"terms":terms});
    observed["correct"] = json!(correct);
    observed["withinBudget"] = json!(within);
    let mut evidence = json!({"workload":"completion.inspect","budget":budget,"revision":revision,
        "samples":samples,"timingsNs":timings});
    evidence["outputs"] = Value::Object(outputs);
    outcome(correct && within, expected, observed, evidence, unavailable)
}

pub(super) fn performance(_worker: &mut Worker, case: &Value, budget: u16) -> Result<Value, Fault> {
    Ok(measure(workload(case)?, budget, |source, budget| {
        let start = Instant::now();
        let output = completion::inspect(source, UNIT, budget);
        let elapsed = u64::try_from(start.elapsed().as_nanos()).unwrap_or(u64::MAX);
        (output, elapsed)
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str =
        "lemma selfEqual\n  let n : ℕ\n  show n = n\nproof\n  by reflexivity\nend\n";

    fn performance_case() -> Value {
        json!({"source":SOURCE,"samples":3,"maxNs":5000,"names":["selfEqual"],"terms":["rfl"]})
    }

    #[test]
    fn invalid_controls() {
        let marker = SOURCE.find('ℕ').unwrap();
        for v in [
            json!({"source":SOURCE,"stage":"resolve","code":"proof.hole","span":[marker,marker+1]}),
            json!({"source":SOURCE,"stage":"all","code":"proof.hole","span":[0,0]}),
            json!({"source":SOURCE,"stage":"resolve","code":"proof.hole","span":[0,0],"skip":true}),
            json!({"source":SOURCE,"stage":"resolve","code":"proof.hole"}),
        ] {
            assert_eq!(rejection_case(&v).err().unwrap().code, "test.invalid");
        }
        for v in [
            json!({"source":SOURCE,"language":"lath","expectedClass":"opaque","names":["selfEqual"]}),
            json!({"source":SOURCE,"language":"lath","expectedClass":"natural","names":[]}),
            json!({"source":SOURCE,"language":"lath","expectedClass":"natural","names":["x","x"]}),
            json!({"source":SOURCE,"language":"lean","expectedClass":"natural","names":["x"],"verified":true}),
        ] {
            assert_eq!(conversion_case(&v).err().unwrap().code, "test.invalid");
        }
        for (field, value) in [
            ("samples", json!(0)),
            ("samples", json!(101)),
            ("samples", json!(true)),
            ("maxNs", json!(0)),
            ("maxNs", json!(60_000_000_001_u64)),
            ("names", json!([])),
            ("terms", json!([""])),
            ("command", json!("ignored")),
        ] {
            let mut case = performance_case();
            case[field] = value;
            assert_eq!(workload(&case).err().unwrap().code, "test.invalid");
        }
    }

    #[test]
    fn precise_rejections() {
        let source = SOURCE.replace("reflexivity", "?gap");
        let offset = source.find("?gap").unwrap();
        let test = |s: &str, stage: &str, code: &str, span: [usize; 2], budget: u16| {
            let case =
                rejection_case(&json!({"source":s,"stage":stage,"code":code,"span":span})).unwrap();
            let report = completion::inspect(s, UNIT, budget);
            rejected(case, report, false)
        };
        let span = [offset, offset + 4];
        let good = test(&source, "resolve", "proof.hole", span, 512);
        assert_eq!(good["passed"], true, "{}", good["observed"]);
        for result in [
            test(&source, "verify", "proof.hole", span, 512),
            test(&source, "resolve", "proof.hole", [offset, offset + 3], 512),
            test(&source, "resolve", "axiom.unapproved", span, 512),
            test(SOURCE, "resolve", "proof.hole", span, 512),
        ] {
            assert_eq!(result["passed"], false);
            assert_eq!(result["evidence"]["unit"], UNIT);
        }
        assert_eq!(
            test("bad\n", "parse", "syntax.invalid", [0, 4], 512)["passed"],
            true
        );
        let start = SOURCE.find("reflexivity").unwrap();
        assert_eq!(
            test(SOURCE, "completion", "derive.exhausted", [start, start], 0)["passed"],
            true
        );
    }

    #[test]
    fn independent_measurements() {
        let run = |wrong: bool, slow: bool| {
            let mut n = 0;
            measure(
                workload(&performance_case()).unwrap(),
                512,
                |source, budget| {
                    n += 1;
                    let mut report = completion::inspect(source, UNIT, budget);
                    if wrong && n == 2 {
                        report["completion"]["entries"][0]["term"] = json!("different proof");
                    }
                    (report, if slow && n == 3 { 5001 } else { 5000 })
                },
            )
        };
        let good = run(false, false);
        assert_eq!(good["passed"], true, "{}", good["observed"]);
        assert_eq!(good["observed"]["verified"], false);
        assert_eq!(good["evidence"]["timingsNs"], json!([5000, 5000, 5000]));
        assert_eq!(good["evidence"]["samples"].as_array().unwrap().len(), 3);
        assert_eq!(good["evidence"]["outputs"].as_object().unwrap().len(), 1);
        let wrong = run(true, false);
        assert_eq!(wrong["passed"], false);
        assert_eq!(wrong["evidence"]["samples"][1]["correct"], false);
        assert_eq!(wrong["observed"]["terms"], json!(["different proof"]));
        let slow = run(false, true);
        assert_eq!(slow["passed"], false);
        assert_eq!(slow["observed"]["correct"], true);
        assert_eq!(slow["evidence"]["timingsNs"], json!([5000, 5000, 5001]));
        assert_eq!(slow["observed"]["withinBudget"], false);
    }

    #[test]
    fn missing_conversion_evidence() {
        let case = conversion_case(&json!({"source":SOURCE,"language":"lath",
            "expectedClass":"natural","names":["selfEqual"]}))
        .unwrap();
        let mut missing = json!({"status":"converted","converted":true,"class":"natural",
            "verified":true,"lowLevel":{"declarations":[{"name":"selfEqual"}]},
            "reconstructed":SOURCE,"fidelity":{"proofStructure":"checked"}});
        assert!(!correspondence(&missing, &case, 512));
        missing["replay"] = completion::inspect(SOURCE, UNIT, 512);
        assert!(!correspondence(&missing, &case, 512));
    }
}
