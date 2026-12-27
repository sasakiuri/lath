//! Proof choices refer to one bounded search on a single immutable input.
//! Never accept caller-supplied proof terms, premise lists or candidate ranks.

use super::{
    select::{items, span},
    sha256, Call, Fault,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;

fn unavailable() -> Fault {
    Fault::unavailable("step.context", "Missing proof candidate provenance")
}

pub(super) fn complete(row: &Value) -> bool {
    row["missing"] == json!([])
        && row["remaining"] == json!([])
        && row["verified"] == false
        && row["reference"].is_string()
        && matches!(
            row["kind"].as_str(),
            Some("local" | "theorem" | "derivation")
        )
        && (row["kind"] != "derivation" || row["term"].is_string())
}

// A local head is itself evidence, even when no further argument is
// needed. Preserve argument positions when some prerequisites are open.
fn facts(row: &Value, origins: &BTreeMap<&str, Value>) -> Option<Vec<Value>> {
    let mut facts = Vec::new();
    if row["kind"] == "local" {
        let head = origins.get(row["id"].as_str()?)?;
        facts.push(json!({"role":"head","premise":head}));
    }
    for (index, id) in row["evidence"].as_array()?.iter().enumerate() {
        if !id.is_null() {
            let premise = origins.get(id.as_str()?)?;
            facts.push(json!({"role":"argument","index":index,"premise":premise}));
        }
    }
    // A direct input may be a subproof whose own leaves are local
    // assumptions. Keep the postorder index to disambiguate repeated uses.
    for (link, entry) in items(&row["trace"]["links"]).iter().enumerate() {
        if let Some(id) = entry["source"].as_str() {
            if !items(&row["evidence"]).iter().any(|source| source == id) {
                let premise = origins.get(id)?;
                facts.push(json!({"role":"link","index":link,"premise":premise}));
            }
        }
    }
    Some(facts)
}

fn scope(call: &Call, search: &Value) -> Value {
    json!([
        "lath.proofChoice",
        1,
        call.receipt["snapshot"],
        call.receipt["settings"]["budget"],
        search["unit"],
        search["revision"],
        search["declaration"],
        search["stepId"],
        search["reasonId"],
        search["typedGoal"],
        search["origin"]
    ])
}

fn identity(scope: &Value, row: &Value) -> Result<String, Fault> {
    let data = serde_json::to_vec(&(scope, row)).map_err(|_| unavailable())?;
    Ok(sha256(&data))
}

pub(super) fn matches(call: &Call, search: &Value, candidate: &Value) -> bool {
    let mut row = candidate.clone();
    let id = row.as_object_mut().and_then(|v| v.remove("candidateId"));
    search["completion"]["candidates"] == search["candidates"]
        && identity(&scope(call, search), &row).is_ok_and(|s| id == Some(json!(s)))
}

pub(super) fn attach(call: &Call, report: &Value, search: &mut Value) -> Result<(), Fault> {
    let syntax = items(&report["resolution"]["mir"]["syntax"])
        .iter()
        .filter_map(|s| Some((s["id"].as_str()?, span(&s["span"])?)))
        .collect::<BTreeMap<_, _>>();
    let mut origins = BTreeMap::new();
    for node in items(&search["context"]) {
        let id = node["id"].as_str().ok_or_else(unavailable)?;
        let Some(proposition) = search["premises"].get(id) else {
            continue;
        };
        let key = node["origin"].as_str().ok_or_else(unavailable)?;
        let &[a, b] = syntax.get(key).ok_or_else(unavailable)?;
        if a >= b || call.source.get(a..b).is_none() || origins.contains_key(id) {
            return Err(unavailable());
        }
        origins.insert(
            id,
            json!({"id":id,"name":node["name"],"span":[a,b],"type":proposition}),
        );
    }

    // In a "since" block a proved side condition has the step itself
    // as its source. Do not present it as a variable from another scope.
    for condition in items(&search["completion"]["conditions"]) {
        if condition["source"] == search["stepId"] {
            let id = search["stepId"].as_str().ok_or_else(unavailable)?;
            origins.insert(
                id,
                json!({"id":id,"name":condition["rule"],
                "span":search["source"],"type":condition["goal"]}),
            );
        }
    }

    let scope = scope(call, search);
    let mut candidates = items(&search["candidates"]).to_vec();
    for row in &mut candidates {
        row["premiseSources"] = json!(facts(row, &origins).ok_or_else(unavailable)?);
        row["complete"] = json!(complete(row));
        row["candidateId"] = json!(identity(&scope, row)?);
    }
    search["completion"]["candidates"] = json!(candidates);
    search["candidates"] = Value::Array(candidates);
    Ok(())
}

pub(super) fn choose<'a>(search: &'a Value, id: Option<&str>) -> Result<Option<&'a Value>, Fault> {
    let rows = items(&search["candidates"]);
    let Some(id) = id else {
        return Ok(rows.iter().find(|row| complete(row)));
    };
    let mut found = rows.iter().filter(|row| row["candidateId"] == id);
    let row = found.next().ok_or_else(|| {
        Fault::new(
            "proof.unknown_candidate",
            "No candidate with that identity in this search. Refresh the choices.",
        )
    })?;
    if found.next().is_some() {
        return Err(unavailable());
    }
    if !complete(row) {
        return Err(Fault::new(
            "proof.incomplete_candidate",
            "The chosen candidate still has open prerequisites",
        ));
    }
    Ok(Some(row))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::service::Session;

    const KEEP:&str="lemma keep\n  let P : Prop\n  assume h : P\n  assume k : P\n  show P\nproof\n  by ?reason\nend\n";
    const PRODUCT:&str="lemma keep\nlet x,u,v ∈ ℝ\nassume hu : 0 < u\nassume hv : 0 < v\nshow x < x + u*v\nproof\nsince 0 < u*v\n  x < x + u*v\ntherefore x < x + u*v\nend\n";

    fn request(session: &mut Session, method: &str, source: &str, extra: Value) -> Value {
        let mut params =
            json!({"unit":"Main.lath","source":source,"declaration":"keep","step":"s1"});
        params
            .as_object_mut()
            .unwrap()
            .extend(extra.as_object().unwrap().clone());
        let line = json!({"version":2,"method":method,"id":1,"params":params}).to_string();
        session.request(line.as_bytes())
    }

    #[test]
    fn equal_statements_are_distinct_scoped_choices() {
        let mut session = Session::default();
        let data = request(&mut session, "search", KEEP, json!({}));
        let search = &data["result"];
        let rows = items(&search["candidates"]);
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[0]["type"], rows[1]["type"]);
        assert_ne!(rows[0]["id"], rows[1]["id"]);
        assert_ne!(rows[0]["candidateId"], rows[1]["candidateId"]);
        assert_eq!(choose(search, None).unwrap().unwrap(), &rows[0]);
        for row in rows {
            assert_eq!(row["complete"], true);
            let fact = &row["premiseSources"][0]["premise"];
            assert_eq!(fact["id"], row["id"]);
            let [a, b] = span(&fact["span"]).unwrap();
            assert_eq!(row["name"], &KEEP[a..b]);
            assert_eq!(
                choose(search, row["candidateId"].as_str())
                    .unwrap()
                    .unwrap(),
                row
            );
        }
        let id = &rows[1]["candidateId"];
        let changed = KEEP.replace("assume k : P", "assume z : P");
        for (source, params) in [
            (changed.as_str(), json!({"candidateId":id})),
            (KEEP, json!({"candidateId":id,"unit":"Other.lath"})),
            (KEEP, json!({"candidateId":id,"budget":2})),
            (KEEP, json!({"candidateId":"0".repeat(64)})),
        ] {
            let response = request(&mut session, "prove", source, params);
            assert_eq!(response["error"]["code"], "proof.unknown_candidate");
            assert!(response["result"].is_null());
        }
        assert!(session.worker.is_none());
    }

    #[test]
    fn partial_candidate_never_falls_back_to_complete_one() {
        let mut session = Session::default();
        let src="lemma keep\nlet a,b,c : ℝ\nassume h : a ≤ b\nassume k : b < c\nshow a < c\nproof\nby ?reason\nend";
        let data = request(&mut session, "search", src, json!({}));
        let rows = items(&data["result"]["candidates"]);
        assert_eq!(rows[0]["complete"], true);
        assert_eq!(rows[1]["remaining"], json!(["a < b"]));
        assert_eq!(rows[1]["premiseSources"][0]["index"], 1);
        assert_eq!(rows[1]["complete"], false);
        let bad = request(
            &mut session,
            "prove",
            src,
            json!({"candidateId":rows[1]["candidateId"]}),
        );
        assert_eq!(bad["error"]["code"], "proof.incomplete_candidate");
        assert!(bad["result"].is_null());
        assert!(session.worker.is_none());
    }

    #[test]
    fn since_reports_its_leaves_and_the_failed_sign() {
        let mut session = Session::default();
        let data = request(&mut session, "search", PRODUCT, json!({}));
        let row = &data["result"]["candidates"][0];
        let origins = items(&row["premiseSources"]);
        assert_eq!(
            origins
                .iter()
                .map(|u| &u["premise"]["name"])
                .collect::<Vec<_>>(),
            ["mul_pos", "hu", "hv"]
        );
        for (remove, missing, name) in [
            ("assume hv : 0 < v\n", "0 < v", "hu"),
            ("assume hu : 0 < u\n", "0 < u", "hv"),
        ] {
            let changed = PRODUCT.replace(remove, "");
            let reply = request(&mut session, "search", &changed, json!({}));
            let partial = &reply["result"]["candidates"][0];
            assert_eq!(partial["remaining"], json!([missing]), "{}", reply["error"]);
            assert_eq!(partial["premiseSources"][0]["premise"]["name"], name);
            assert_eq!(partial["complete"], false);
            assert_eq!(reply["result"]["completion"]["status"], "unresolved");
        }
    }
}
