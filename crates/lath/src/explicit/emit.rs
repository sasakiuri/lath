//! Assemble checked MIR declarations and proof lines. Intervals in both
//! documents are half-open UTF-8 byte offsets. Never read source tokens to
//! recover a Lean expression or a proof.

use super::{blocks, malformed};
use crate::{
    target_mir::{self, Body, Graph},
    Error,
};
use serde_json::{json, Value};
use std::collections::HashMap;

/// A generated comparison retains the typed endpoints at elaboration,
/// as a handwritten calculation would. No serialized input is accepted.
pub(crate) struct Derived {
    pub(crate) term: String,
    pub(crate) comparison: Option<String>,
}

type Span = [usize; 2];
type Result<T> = std::result::Result<T, Error>;

pub(super) fn expression(resolution: &Value, id: &str) -> Result<String> {
    let mir = &resolution["mir"];
    Graph::new(mir)?.proof_expression(mir, id)
}

#[derive(Default)]
struct Locations<'a> {
    declarations: HashMap<&'a str, Span>,
    generated: HashMap<&'a str, Span>,
}

impl<'a> Locations<'a> {
    // The same source action can introduce multiple proof lines. A branch
    // or a nested proof owns its entire block, including its children.
    fn extend(&mut self, id: &'a str, [start, end]: Span) {
        self.generated
            .entry(id)
            .and_modify(|span| {
                span[0] = span[0].min(start);
                span[1] = span[1].max(end);
            })
            .or_insert([start, end]);
    }

    fn line(
        &mut self,
        graph: &Graph<'a>,
        decl: &str,
        owner: &str,
        line: &str,
        end: usize,
    ) -> Result<()> {
        let row = graph.row(owner)?;
        let id = row["id"].as_str().ok_or_else(malformed)?;
        let (mut current, reason) = match row["kind"].as_str() {
            Some("reason") => (graph.owner(id)?, Some(id)),
            Some("step") => match graph.targets(id, "reason") {
                [] => (id, None),
                [reason] => (id, Some(*reason)),
                _ => return Err(malformed()),
            },
            Some("branch") => (id, None),
            _ => return Err(malformed()),
        };
        if let Some(reason) = reason {
            // A shared line contains the typed fact or calculation link,
            // followed by its evidence. A nested proof has its own lines.
            let evidence = line
                .strip_prefix("exact ")
                .or_else(|| line.split_once(" := ").map(|(_, body)| body))
                .or_else(|| (row["kind"] == "reason").then_some(line));
            if let Some(text) = evidence.filter(|s| *s != "by" && !s.is_empty()) {
                let term = text.strip_prefix("by exact ").unwrap_or(text);
                self.extend(reason, [end - term.len(), end]);
            }
        }
        // The resolver bounds proof nesting at 48, with at most one
        // branch and one step for each enclosing level.
        for _ in 0..=128 {
            if current == decl {
                return Ok(());
            }
            if !matches!(
                graph.row(current)?["kind"].as_str(),
                Some("step" | "branch")
            ) {
                return Err(malformed());
            }
            self.extend(current, [end - line.len(), end]);
            current = graph.owner(current)?;
        }
        Err(malformed())
    }

    fn ordered(&self, graph: &Graph<'a>, mir: &'a Value) -> Result<Vec<Value>> {
        let mut syntax = HashMap::new();
        for node in mir["syntax"].as_array().ok_or_else(malformed)? {
            let key = node["id"].as_str().ok_or_else(malformed)?;
            if syntax.insert(key, &node["span"]).is_some() {
                return Err(malformed());
            }
        }
        let mut rows = vec![];
        for node in mir["nodes"].as_array().ok_or_else(malformed)? {
            if !matches!(
                node["kind"].as_str(),
                Some("declaration" | "step" | "branch" | "reason")
            ) {
                continue;
            }
            let id = node["id"].as_str().ok_or_else(malformed)?;
            let origin = graph.one(id, "origin")?;
            if node["origin"] != origin {
                return Err(malformed());
            }
            let source = if let Some(span) = self.declarations.get(id) {
                *span
            } else {
                serde_json::from_value((*syntax.get(origin).ok_or_else(malformed)?).clone())
                    .map_err(|_| malformed())?
            };
            let generated = self.generated.get(id).ok_or_else(malformed)?;
            if source[0] >= source[1] || generated[0] >= generated[1] {
                return Err(malformed());
            }
            rows.push(json!({"id":id,"source":source,"generated":generated}));
        }
        Ok(rows)
    }
}

/// The private caller has just resolved a source snapshot. No serialized
/// input or pre-existing candidate may substitute for that resolution.
pub(super) fn emit(resolution: &Value) -> Result<Value> {
    with_terms(resolution, &Default::default())
}

pub(crate) fn with_terms(resolution: &Value, terms: &HashMap<String, Derived>) -> Result<Value> {
    if resolution["complete"] != true
        || !resolution["diagnostics"]
            .as_array()
            .is_some_and(Vec::is_empty)
    {
        return Err(Error::new(
            0,
            "explicit proof requires complete source resolution",
        ));
    }
    let mir = &resolution["mir"];
    let graph = Graph::new(mir)?;
    let mut locations = Locations::default();
    let mut code = String::from("import Mathlib.Data.Real.Basic\n");
    let mut names = vec![];
    for declaration in target_mir::declarations(&graph, mir)? {
        let id = declaration.id;
        names.push(declaration.name);
        code.push('\n');
        let start = code.len();
        match declaration.body {
            Body::Definition(command) => code.push_str(&command),
            Body::Statement(statement) => {
                code.push_str(&format!(
                    "theorem {} : {statement} := by",
                    target_mir::quoted(declaration.name)
                ));
                let binders = graph.targets(id, "binds");
                if !binders.is_empty() {
                    code.push_str("\n  intro");
                    for &binder in binders {
                        let n = target_mir::name(graph.row(binder)?)?;
                        code.push_str(&format!(" «{n}»"));
                    }
                }
                let lines = blocks::with_terms(resolution, id, terms)?;
                if lines.is_empty() {
                    return Err(malformed());
                }
                for (level, line, owner) in lines {
                    if level > 128
                        || line.is_empty()
                        || line.contains(['\n', '\r', '\0'])
                        || line.trim() != line
                    {
                        return Err(malformed());
                    }
                    code.push('\n');
                    code.extend(std::iter::repeat_n(' ', 2 * (level + 1)));
                    code.push_str(&line);
                    locations.line(&graph, id, &owner, &line, code.len())?;
                }
            }
        }
        locations.declarations.insert(id, declaration.span);
        locations.extend(id, [start, code.len()]);
        code.push('\n');
    }
    let origins = locations.ordered(&graph, mir)?;
    Ok(json!({"code":code,"names":names,"origins":origins}))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir;

    fn slice<'a>(text: &'a str, span: &Value) -> &'a str {
        let [start, end]: Span = serde_json::from_value(span.clone()).unwrap();
        &text[start..end]
    }

    fn resolved(source: &str) -> Value {
        let r = mir::resolve(source, "Test").unwrap();
        assert_eq!(r["diagnostics"], json!([]));
        r
    }

    #[test]
    fn definition_and_explicit_claim_share_exact_typed_endpoints() {
        let def = "private define lift(n : ℕ) : ℝ = (↑n : ℝ)\r\n";
        let claim = "public theorem chosen\r\nlet n : ℕ\r\nassume p : lift n = lift n\r\nassume q : lift n = lift n\r\nshow lift n = lift n\r\nproof\r\nby q\r\nend";
        let source = format!("-- π\r\n{def}{claim}");
        let r = resolved(&source);
        let result = emit(&r).unwrap();
        assert_eq!(result["names"], json!(["lift", "chosen"]));
        let lean = result["code"].as_str().unwrap();
        assert!(lean.starts_with("import Mathlib.Data.Real.Basic\n\n"));
        assert!(lean.contains("intro «n» «p» «q»"));
        let rows = result["origins"].as_array().unwrap();
        assert_eq!(rows.len(), 4);
        assert_eq!(slice(&source, &rows[0]["source"]), def);
        assert_eq!(slice(&source, &rows[1]["source"]), claim);
        assert_eq!(
            slice(lean, &rows[0]["generated"]),
            target_mir::render(&r).unwrap()[0].code
        );
        assert!(slice(lean, &rows[1]["generated"]).starts_with("theorem «chosen» : (∀"));
        assert_eq!(slice(&source, &rows[3]["source"]), "q");
        assert_eq!(slice(lean, &rows[3]["generated"]), "«q»");
        assert_eq!(slice(lean, &rows[2]["generated"]), "exact «q»");
    }

    #[test]
    fn branches_and_multiline_steps_keep_all_children_inside_their_ranges() {
        let source = "lemma choosePair\nlet n : ℕ\nassume h : n = n\nshow (∃ k : ℕ, k = k) ∧ n = n\nproof\nfirst part\nchoose k = n\nby h\nsecond part\nhave p : n = n\nproof\nby h\nend\nby p\nend";
        for (manuscript, expected) in [
            (source.to_owned(), "refine ⟨«n», ?_⟩"),
            (
                source.replace(
                    "by h\nsecond part",
                    "have selected : k = k by h\nby selected\nsecond part",
                ),
                "let «k» : ℕ := «n»\n    apply _root_.Exists.intro «k»",
            ),
        ] {
            let r = resolved(&manuscript);
            let out = emit(&r).unwrap();
            let origins = out["origins"].as_array().unwrap();
            let index: HashMap<_, _> = origins
                .iter()
                .map(|row| (row["id"].as_str().unwrap(), &row["generated"]))
                .collect();
            assert_eq!(origins.len(), index.len());
            let graph = Graph::new(&r["mir"]).unwrap();
            let code = out["code"].as_str().unwrap();
            let mut choices = 0;
            for row in r["mir"]["nodes"].as_array().unwrap() {
                if matches!(row["kind"].as_str(), Some("step" | "reason" | "branch")) {
                    let id = row["id"].as_str().unwrap();
                    let inner = index[id];
                    let outer = index[graph.owner(id).unwrap()];
                    assert!(outer[0].as_u64().unwrap() <= inner[0].as_u64().unwrap());
                    assert!(outer[1].as_u64().unwrap() >= inner[1].as_u64().unwrap());
                    if row["form"] == "choose" {
                        choices += 1;
                        assert_eq!(slice(code, inner), expected);
                    }
                }
            }
            assert_eq!(choices, 1);
        }
    }

    #[test]
    fn absent_context_and_missing_origins_block_emission() {
        let source = "lemma chooseSelf\nlet n : ℕ\nshow ∃ k : ℕ, k = k\nproof\nchoose k = n\nby reflexivity\nend";
        let r = resolved(source);
        let witness = r["mir"]["edges"]
            .as_array()
            .unwrap()
            .iter()
            .find(|e| e["role"] == "witness")
            .unwrap();
        let id = witness["to"].as_str().unwrap();
        assert_eq!(expression(&r, id).unwrap(), "«n»");
        let mut altered = r.clone();
        altered["mir"]["edges"]
            .as_array_mut()
            .unwrap()
            .retain(|e| e["role"] != "context");
        assert!(expression(&altered, id).is_err());
        let mut broken = r.clone();
        broken["mir"]["edges"]
            .as_array_mut()
            .unwrap()
            .retain(|e| e["role"] != "origin");
        assert!(emit(&broken).is_err());
        let open = mir::resolve(&source.replace("reflexivity", "?gap"), "Test").unwrap();
        assert!(emit(&open).is_err());
    }
}
