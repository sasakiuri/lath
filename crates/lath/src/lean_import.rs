//! Inert, closed Lean input grammar. No user command or raw source slice is
//! forwarded to the worker. Retain the source even if preflight rejects it.

mod syntax;

use crate::{settings::sha256, worker::Worker, Error};
use serde_json::{json, Value};

type Span = [usize; 2];
type Checked<T> = Result<T, Failure>;

struct Failure {
    span: Span,
    message: &'static str,
}

impl Failure {
    fn at(offset: usize, message: &'static str) -> Self {
        Self {
            span: [offset, offset],
            message,
        }
    }
}

#[derive(Clone, Copy)]
struct Token<'a> {
    word: &'a str,
    span: Span,
    line: usize,
    indent: usize,
}

fn scan(source: &str) -> Checked<Vec<Token<'_>>> {
    if source.len() > 1_048_576 {
        return Err(Failure::at(0, "Lean source exceeds the input limit"));
    }
    let mut tokens = vec![];
    let mut offset = 0;
    for (line, physical) in source.split_inclusive('\n').enumerate() {
        let text = physical
            .strip_suffix("\r\n")
            .or_else(|| physical.strip_suffix('\n'))
            .unwrap_or(physical);
        if let Some(i) = text.find(|c: char| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}'))
        {
            return Err(Failure {
                span: [
                    offset + i,
                    offset + i + text[i..].chars().next().unwrap().len_utf8(),
                ],
                message: "Unexpected control character",
            });
        }
        let mut i = 0;
        while i < text.len() {
            let rest = &text[i..];
            let start = offset + i;
            let bad = |n, message| Failure {
                span: [start, start + n],
                message,
            };
            if rest.starts_with("--") {
                break;
            }
            if rest.starts_with(' ') {
                i += 1;
                continue;
            }
            if rest.starts_with("/-") {
                return Err(bad(2, "Block comments are unsupported"));
            }
            // Forbid combined Lean tokens that would be read differently
            // from our separate punctuation or an approved application.
            const GLUED: &str =
                "congr( sepBy1( sepBy( without_cdot_impl( without_cdot( datespec( ofNat( →r →o ℕ+";
            if let Some(token) = GLUED.split_ascii_whitespace().find(|p| rest.starts_with(p)) {
                return Err(bad(token.len(), "Unsupported combined Lean token"));
            }
            let first = rest.chars().next().unwrap();
            let width = if rest.starts_with("congrArg₂") {
                "congrArg₂".len()
            } else if rest.starts_with("div_mul_cancel₀") {
                "div_mul_cancel₀".len()
            } else if first.is_ascii_alphabetic() {
                rest.bytes()
                    .take_while(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'.'))
                    .count()
            } else if first.is_ascii_digit() {
                let n = rest.bytes().take_while(u8::is_ascii_digit).count();
                if n > 256
                    || rest
                        .as_bytes()
                        .get(n)
                        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
                {
                    return Err(bad(n, "Expected a bounded decimal numeral"));
                }
                n
            } else if first == '«' {
                let j = rest
                    .find('»')
                    .ok_or_else(|| bad(rest.len(), "Unclosed escaped identifier"))?;
                j + '»'.len_utf8()
            } else if rest.starts_with(":=") || rest.starts_with("=>") || rest.starts_with("?_") {
                2
            } else if rest.starts_with(".pos") {
                4
            } else if "ℕℤℚℝ(){}[]:,+-/*^=≠<≤↑∀∃∈⊆∪∩∧∨→←↔¬⊥∘⟨⟩·|_".contains(first)
            {
                first.len_utf8()
            } else {
                return Err(bad(first.len_utf8(), "Unsupported Lean token"));
            };
            if tokens.len() >= 32768 || width > 512 {
                return Err(bad(width, "Lean token limit"));
            }
            let id_part = |c: char| {
                c.is_ascii_alphanumeric()
                    || matches!(c, '«' | '»' | '_' | '₀' | '₂' | 'ℕ' | 'ℤ' | 'ℚ' | 'ℝ')
            };
            if rest[..width].ends_with(id_part) && rest[width..].starts_with(id_part) {
                return Err(bad(width, "Unexpected adjacent identifier fragments"));
            }
            tokens.push(Token {
                word: &rest[..width],
                span: [start, start + width],
                line,
                indent: i,
            });
            i += width;
        }
        offset += physical.len();
    }
    Ok(tokens)
}

struct Document {
    code: String,
    declarations: Vec<Value>,
    // Original and reconstructed byte intervals in token order.
    mapping: Vec<[Span; 2]>,
}

impl Document {
    fn params(&self) -> Value {
        let names: Vec<_> = self.declarations.iter().map(|d| &d["name"]).collect();
        json!({"code":self.code,"names":names,"closure":1})
    }
}

// The worker receives only the admitted, reconstructed spelling. Reparse
// the archive to bind that exact request and its origin map to the input.
// This consistency check alone grants no proof or conversion credit.
pub(crate) fn matches_submission(source: &str, input: &Value) -> bool {
    syntax::parse(source).is_ok_and(|doc| {
        input["evidence"]["request"]["params"] == doc.params()
            && input["declarations"] == Value::Array(doc.declarations)
            && input["mapping"] == json!(doc.mapping)
    })
}

/// Syntax and lexical scope only. No Lean process or project lookup.
pub fn inspect(source: &str) -> Result<Value, Error> {
    syntax::parse(source)
        .map(|doc| Value::Array(doc.declarations))
        .map_err(|e| Error::new(e.span[0], e.message))
}

pub(crate) fn environment() -> Value {
    let manifest = include_bytes!("../../../lake-manifest.json");
    let lock: Value = serde_json::from_slice(manifest).expect("bundled manifest");
    let mathlib = lock["packages"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| p["name"] == "mathlib")
        .expect("pinned Mathlib");
    json!({
        "protocol":2, "lean":include_str!("../../../lean-toolchain").trim(),
        "manifest":sha256(manifest), "mathlib":mathlib["rev"],
        "adapter":sha256(include_bytes!("../../../backends/lean/Main.lean")),
        "search":sha256(include_bytes!("../../../backends/lean/Search.lean"))
    })
}

fn diagnostic(code: &str, span: Span, message: &str) -> Value {
    json!({"code":code,"span":span,"message":message})
}

fn original_span(code: &str, mapping: &[[Span; 2]], diagnostic: &Value) -> Span {
    let Some(line) = diagnostic["line"].as_u64().and_then(|x| x.checked_sub(1)) else {
        return [0, 0];
    };
    let column = diagnostic["column"].as_u64().unwrap_or(1).saturating_sub(1) as usize;
    let offset: usize = code
        .split_inclusive('\n')
        .take(line as usize)
        .map(str::len)
        .sum();
    let bytes: usize = code[offset..]
        .chars()
        .take_while(|&c| c != '\n')
        .take(column)
        .map(char::len_utf8)
        .sum();
    let pos = offset + bytes;
    let i = mapping.partition_point(|[_, generated]| generated[1] <= pos);
    mapping
        .get(i)
        .or_else(|| mapping.last())
        .map_or([0, 0], |m| m[0])
}

/// Elaborate only after the whole input is admitted. An imported declaration
/// retains its checked Core but cannot by itself certify any conversion.
pub fn import(worker: &mut Worker, source: &str, unit: &str) -> Value {
    import_live(worker, source, unit, &mut None)
}

// The caller holding the live session can compare a checked conversion.
// A saved report never grants this capability.
pub(crate) fn import_live(
    worker: &mut Worker,
    source: &str,
    unit: &str,
    checked: &mut Option<crate::worker::Reply>,
) -> Value {
    *checked = None;
    let mut report = json!({
        "version":1,"verified":false,"source":source,"revision":sha256(source.as_bytes()),
        "unit":unit,"environment":environment(),"status":"unsupported","submitted":false,
        "diagnostics":[],"declarations":[],"mapping":[],"evidence":null
    });
    if unit.is_empty() {
        report["diagnostics"] = json!([diagnostic(
            "conversion.unsupported",
            [0, 0],
            "Missing source identity"
        )]);
        return report;
    }
    let doc = match syntax::parse(source) {
        Ok(doc) => doc,
        Err(e) => {
            report["diagnostics"] =
                json!([diagnostic("conversion.unsupported", e.span, e.message)]);
            return report;
        }
    };
    let request = json!({"version":2,"method":"verify","params":doc.params()});
    report["submitted"] = json!(true);
    report["declarations"] = Value::Array(doc.declarations);
    report["mapping"] = json!(doc.mapping);
    let reply = match worker.verify_generated(request, false) {
        Ok(reply) => reply,
        Err(e) => {
            report["status"] = json!("unavailable");
            report["diagnostics"] = json!([diagnostic(e.code, [0, source.len()], &e.message)]);
            return report;
        }
    };
    // Worker::verify_generated already validates the request-bound DAGs,
    // ordered names, imports and complete per-declaration axiom evidence.
    let mut diagnostics = vec![];
    for item in reply.result["diagnostics"].as_array().into_iter().flatten() {
        let span = original_span(&doc.code, &doc.mapping, item);
        let mut d = diagnostic(
            "conversion.lean",
            span,
            item["message"].as_str().unwrap_or("Lean diagnostic"),
        );
        d["severity"] = item["severity"].clone();
        diagnostics.push(d);
    }
    let status = match reply.result["status"].as_str() {
        Some("accepted") => {
            let matched = report["declarations"]
                .as_array()
                .unwrap()
                .iter()
                .enumerate()
                .all(|(i, d)| {
                    let core = &reply.result["declarations"][i];
                    let expected = if d["kind"] == "def" { "def" } else { "theorem" };
                    core["kind"] == expected && core["name"] == d["name"]
                });
            if matched {
                "imported"
            } else {
                diagnostics.push(diagnostic(
                    "conversion.inventory",
                    [0, source.len()],
                    "Incorrect declaration inventory",
                ));
                "unavailable"
            }
        }
        Some("rejected" | "audit_failed") => {
            if diagnostics.is_empty() {
                diagnostics.push(diagnostic(
                    "conversion.rejected",
                    [0, source.len()],
                    "Lean rejected a declaration or its audit",
                ));
            }
            "rejected"
        }
        _ => {
            diagnostics.push(diagnostic(
                "conversion.incomplete",
                [0, source.len()],
                "Missing Lean judgment",
            ));
            "unavailable"
        }
    };
    report["status"] = json!(status);
    report["diagnostics"] = Value::Array(diagnostics);
    report["evidence"] = json!({"request":reply.request,"result":reply.result});
    if status == "imported" {
        *checked = Some(reply);
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    fn document(body: &str) -> String {
        format!("import Mathlib.Data.Real.Basic\n\n{body}\n")
    }

    #[test]
    fn comments_and_unicode_ranges_survive_without_replaying_comments() {
        let source = "-- λ\r\nimport Mathlib.Data.Real.Basic\r\n\r\nlemma «transport» (p q : Prop)\r\n  (hp : p) (f : p → q) : q := by exact f hp -- #check\r\n";
        let doc = syntax::parse(source).map_err(|e| e.message).unwrap();
        assert!(!doc.code.contains('#'));
        assert!(!doc.code.contains('λ'));
        assert!(doc.code.contains("by exact f hp"));
        assert_eq!(doc.code.len(), source.len());
        let d = &doc.declarations[0];
        assert_eq!(d["name"], "transport");
        assert_eq!(d["body"], "by exact f hp");
        assert_eq!(d["provenance"][0]["source"], "exact f hp");
        for [[a, b], [c, d]] in doc.mapping {
            let original = &source[a..b];
            let generated = &doc.code[c..d];
            assert_eq!(generated, original);
        }
    }

    #[test]
    fn unsupported_suffix_or_branch_blocks_the_whole_document() {
        let good = "theorem assocHere (x : ℕ) : x = x := by rfl";
        for bad in [
            "theorem next : False := by native_decide",
            "unsafe def next : ℕ := 0",
            "theorem next : False := by exact (by run_tac pure ())",
            "theorem «injection» : True := by exact «sorryAx»",
            "theorem x (n : ℕ) : n = n := by\n  exact rfl\n  done",
            "def bad : ℕ := 1\r#check Nat",
            "def «a.b» : ℕ := 1",
            "theorem t : True := by exact Lean.ofReduceBool rfl",
            "theorem t (x : ℕ) : x = x := by\n  induction x with\n  | zero =>\n    rfl\n  | succ k ih =>\n    simp",
        ] {
            let source = document(&format!("{good}\n{bad}"));
            let error = inspect(&source).expect_err(bad);
            assert!(error.offset >= source.find(bad).unwrap());
        }
    }

    #[test]
    fn expressions_and_branch_bindings_have_lexical_extent() {
        let claim = "theorem liftBound (P : ℕ → Prop) (h : ∀ n : ℕ, P n) : ∀ m : ℕ, P m := by\n  intro x\n  exact h x";
        assert!(inspect(&document(claim)).is_ok());
        assert!(inspect(&document(&claim.replace("exact h x", "exact h n"))).is_err());
        assert!(inspect(&document(&claim.replace("intro x", "intro h"))).is_err());
        let split = include_str!("../../../examples/split_bound.lean");
        assert!(inspect(split).is_ok());
        assert!(inspect(&split.replace(":= heq", ":= hlt")).is_err());
    }

    #[test]
    fn reject_reserved_tokens_higher_order_domains_and_inaccessible_variables() {
        for source in [
            "theorem class (n : ℕ) : n = n := rfl",
            "theorem t («class» : True) : True := by exact class",
            "theorem t (f : ℕ → ℕ → ℕ) : f 0 0 = f 0 0 := rfl",
            "theorem t (f : (ℕ → ℕ) → ℕ) : True := True.intro",
            "theorem t (n : ℕ) : n = n := by\n  induction n with\n  | zero =>\n    exact Eq.refl n\n  | succ k ih =>\n    rfl",
            "theorem t (f : ℕ → ℕ) : True := by exact «f»f",
            "theorem t (f : ℕ → ℕ) : True := by exact congr(f)",
        ] {
            assert!(inspect(&document(source)).is_err(),"{source}");
        }
        let quoted = document("theorem t («class» : True) : True := by exact «class»");
        let doc = syntax::parse(&quoted).map_err(|e| e.message).unwrap();
        assert_eq!(doc.code, quoted);
    }

    #[test]
    fn numerical_and_structural_limits_fail_before_request_creation() {
        let deep = format!("def d : ℕ := {}1{}", "(".repeat(64), ")".repeat(64));
        let large = format!("def d : ℕ := {}", "1".repeat(257));
        for fragment in [
            deep.as_str(),
            large.as_str(),
            "def d : ℕ := 0xFF",
            "def d : ℕ := 1e2",
        ] {
            assert!(inspect(&document(fragment)).is_err());
        }
    }

    #[test]
    fn original_locations_follow_reconstructed_identifier_widths() {
        let source = document("theorem difficult (n : ℕ) : n = n := by exact rfl");
        let doc = syntax::parse(&source).map_err(|e| e.message).unwrap();
        let code = doc.code.lines().nth(2).unwrap();
        let col = code[..code.find("rfl").unwrap()].chars().count() + 1;
        let span = original_span(&doc.code, &doc.mapping, &json!({"line":3,"column":col}));
        assert_eq!(&source[span[0]..span[1]], "rfl");
    }
}
