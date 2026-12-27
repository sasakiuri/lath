//! A preview is derived from a freshly assessed set of linked buffers.
//! Keep the root manuscript and only the exported frontier of its imports.
//! A dependency from another package has no embedded source or proof.
use super::{field, html, problem, render, Bibliography, Graph, Index, Result, Unit};
use crate::settings::sha256;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub(super) type Network = BTreeMap<String, Value>;

fn invalid() -> crate::Error {
    problem("evidence", "inconsistent preview graph")
}

fn network(items: &[Value], units: &[Unit], claims: &Network) -> Result<Network> {
    let exports: BTreeSet<_> = units
        .iter()
        .flat_map(|u| u.link["exports"].as_array().into_iter().flatten())
        .filter_map(Value::as_str)
        .collect();
    let roots: BTreeSet<_> = items.iter().filter_map(|i| i["unit"].as_str()).collect();
    let mut nodes = Network::new();
    let mut edges = Vec::new();
    for item in items {
        let Some(id) = item["claim"].as_str() else {
            continue;
        };
        let c = claims.get(id).ok_or_else(invalid)?;
        for key in ["unit", "revision", "source", "state", "form"] {
            if item[key].is_null() || item[key] != c[key] {
                return Err(invalid());
            }
        }
        let mut seen = BTreeSet::new();
        for target in c["dependencies"].as_array().ok_or_else(invalid)? {
            let name = target.as_str().ok_or_else(invalid)?;
            if id == name || !seen.insert(name) {
                return Err(invalid());
            }
            edges.push((id, name));
        }
        let mut axioms = Vec::new();
        for premise in c["axioms"].as_array().ok_or_else(invalid)? {
            let name = premise.as_str().ok_or_else(invalid)?;
            let declaration = claims.get(name).ok_or_else(invalid)?;
            let visible = roots.contains(field(declaration, "unit")) || exports.contains(name);
            // A hidden axiom must still be counted, even though its name
            // is unavailable outside the imported package.
            axioms.push(if visible {
                premise.clone()
            } else {
                Value::Null
            });
        }
        let node = json!({
            "label":item["label"], "form":c["form"], "revision":c["revision"],
            "unit":c["unit"], "path":c["path"], "source":c["source"],
            "state":c["state"], "verified":c["verified"], "authorized":c["authorized"],
            "uses":c["dependencies"], "usedBy":[], "external":false,
            "holes":c["holes"], "axioms":axioms
        });
        if c["id"] != id || nodes.insert(id.to_owned(), node).is_some() {
            return Err(invalid());
        }
    }
    // Only after every display has a label can a missing local endpoint
    // be distinguished from an imported declaration. Never follow private
    // edges through an external package.
    let mut imported = 0;
    for (user, name) in edges {
        if !nodes.contains_key(name) {
            let c = claims.get(name).ok_or_else(invalid)?;
            if c["id"] != name || !exports.contains(name) || roots.contains(field(c, "unit")) {
                return Err(invalid());
            }
            imported += 1;
            nodes.insert(
                name.to_owned(),
                json!({
                    "external":true, "label":format!("X{imported}"), "unit":c["unit"],
                    "revision":c["revision"], "form":c["form"], "state":c["state"],
                    "verified":c["verified"], "uses":null, "usedBy":[]
                }),
            );
        }
        nodes.get_mut(name).ok_or_else(invalid)?["usedBy"]
            .as_array_mut()
            .ok_or_else(invalid)?
            .push(json!(user));
    }
    Ok(nodes)
}

pub(crate) fn preview(
    receipt: &Value,
    units: &[Unit],
    resource: Option<&[u8]>,
    claims: BTreeMap<String, Value>,
) -> Result<Value> {
    let prefix = format!("{}.", field(&receipt["settings"]["package"], "name"));
    let graphs: Vec<_> = units
        .iter()
        .filter(|u| u.name.starts_with(&prefix))
        .map(Graph::new)
        .collect();
    if graphs.is_empty() {
        return Err(problem("unresolved", "empty manuscript"));
    }
    let index = Index::bind(&graphs, Bibliography::load(receipt, resource)?)?;
    let mut page = render::document(&graphs, &index, &claims)?;
    let links = network(
        page["items"].as_array().ok_or_else(invalid)?,
        units,
        &claims,
    )?;
    html::attach(&graphs, &index, &claims, receipt, Some(&links), &mut page)?;
    page["graph"] = Value::Object(links.into_iter().collect());
    page["format"] = json!("lath.preview");
    page["version"] = json!(1);
    page["snapshot"] = receipt["snapshot"].clone();
    page["lockSha256"] = receipt["lockSha256"].clone();
    page["texSha256"] = json!(sha256(field(&page, "tex").as_bytes()));
    page["bibliography"] = index.bibliography.map_or(Value::Null, |book| book.info);
    Ok(page)
}
