//! Only fixed templates and resolved operations produce TeX syntax.
//! No paths, command arguments, comments or preambles come from prose.
use super::{field, Graph, Result};
use crate::mir;

pub(super) const PREAMBLE: &str = r"\documentclass[11pt]{article}
\usepackage{cmap}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage{amsmath,amssymb}
\setlength{\textwidth}{30em}
\setlength{\oddsidemargin}{0.65in}
\setlength{\parindent}{1.2em}
\setlength{\parskip}{2pt}
\setlength{\emergencystretch}{2em}
\newcounter{lathitem}
\begin{document}
";

/// Never leave a pair of carets for TeX's lexical substitution phase.
/// Unknown glyphs have a visible, exact Unicode scalar code. The
/// unmodified UTF-8 text is retained separately in the paper data.
pub(super) fn text(value: &str) -> String {
    let mut out = String::new();
    for c in value.chars() {
        out.push_str(match c {
            '\\' => r"\textbackslash{}",
            '{' => r"\{",
            '}' => r"\}",
            '$' => r"\$",
            '%' => r"\%",
            '#' => r"\#",
            '&' => r"\&",
            '_' => r"\_",
            '^' => r"\textasciicircum{}",
            '~' => r"\textasciitilde{}",
            '<' => r"\textless{}",
            '>' => r"\textgreater{}",
            '|' => r"\textbar{}",
            '[' => "{[}",
            ']' => "{]}",
            'ℕ' => r"\ensuremath{\mathbb{N}}",
            'ℤ' => r"\ensuremath{\mathbb{Z}}",
            'ℚ' => r"\ensuremath{\mathbb{Q}}",
            '≠' => r"\ensuremath{\ne}",
            'ℝ' => r"\ensuremath{\mathbb{R}}",
            '∀' => r"\ensuremath{\forall}",
            '∃' => r"\ensuremath{\exists}",
            '≤' => r"\ensuremath{\le}",
            '∈' => r"\ensuremath{\in}",
            '⊆' => r"\ensuremath{\subseteq}",
            'π' => r"\ensuremath{\pi}",
            '→' => r"\ensuremath{\to}",
            '–' => "--",
            '—' => "---",
            '“' => "\x60\x60",
            '”' => "''",
            _ if c.is_ascii_graphic() || c == ' ' => {
                out.push(c);
                continue;
            }
            _ => {
                out.push_str(&format!(r"\texttt{{[U+{:04X}]}}", c as u32));
                continue;
            }
        });
    }
    out
}

pub(super) fn identifier(value: &str) -> String {
    if value.len() == 1 && value.as_bytes()[0].is_ascii_alphabetic() {
        value.to_owned()
    } else {
        format!(r"\mathrm{{{}}}", text(value))
    }
}

pub(super) fn ty(t: &str) -> Result<String> {
    let s = match t {
        "ℕ" => r"\mathbb{N}".into(),
        "ℤ" => r"\mathbb{Z}".into(),
        "ℚ" => r"\mathbb{Q}".into(),
        "ℝ" => r"\mathbb{R}".into(),
        "Prop" => r"\mathrm{Prop}".into(),
        "Set ℕ" | "Set ℤ" | "Set ℚ" | "Set ℝ" => {
            format!(r"\mathcal{{P}}({})", ty(&t[4..])?)
        }
        _ => {
            let Some((a, b)) = t.split_once(" → ") else {
                return Err(super::problem("formula", t));
            };
            format!(r"{} \to {}", ty(a)?, ty(b)?)
        }
    };
    Ok(s)
}

impl Graph<'_> {
    pub(super) fn formula(&self, id: &str, depth: usize) -> Result<String> {
        if depth > 128 {
            return Err(self.error(id, "limit"));
        }
        let node = self.nodes[id];
        let fail = || self.error(id, "formula");
        if node["kind"] != "expression" || node["status"] != "resolved" {
            return Err(fail());
        }
        let op = field(node, "op");
        let typ = field(node, "type");
        let args = self.targets(id, "operand");
        let mut types = Vec::new();
        if matches!(op, "∀" | "∃") {
            let binder = self.nodes[self.one(id, "binds")?];
            if binder["status"] != "resolved" || binder["id"] != node["binder"] {
                return Err(fail());
            }
            types.push(field(binder, "type"));
        }
        for &arg in args {
            types.push(self.nodes[arg]["type"].as_str().ok_or_else(fail)?);
        }
        if !matches!(op, "reference" | "number" | "annotate")
            && mir::signature(op, &types).as_deref() != Some(typ)
        {
            return Err(fail());
        }
        let sub = |key: &str| self.formula(key, depth + 1);
        let s = match (op, args) {
            ("number", []) if crate::mir::scalar_domain(typ) => field(node, "value").into(),
            ("reference", []) => {
                let target = self.one(id, "refers")?;
                let declared = if let Some(local) = self.nodes.get(target) {
                    &local["type"]
                } else {
                    &self.unit.resolution["mir"]["external"][target]
                };
                if declared != typ || node["ref"] != target {
                    return Err(fail());
                }
                identifier(field(node, "value"))
            }
            ("⊥", []) => r"\bot".into(),
            ("∀" | "∃", [a]) => {
                let quant = if op == "∀" { r"\forall" } else { r"\exists" };
                let var = identifier(field(self.nodes[field(node, "binder")], "name"));
                format!(r"({quant} {var} \in {},\; {})", ty(types[0])?, sub(a)?)
            }
            ("annotate", [a]) if node["value"] == typ && types == [typ] => {
                format!("({} : {})", sub(a)?, ty(typ)?)
            }
            ("↑" | "↑ℤ" | "↑ℚ", [a]) => format!(r"(\uparrow {} : {})", sub(a)?, ty(typ)?),
            ("/", [a, b]) => format!(r"(\frac{{{}}}{{{}}} : {})", sub(a)?, sub(b)?, ty(typ)?),
            ("neg", [a]) => format!("(-{} : {})", sub(a)?, ty(typ)?),
            ("-", [a, b]) if matches!(typ, "ℕ" | "ℤ" | "ℚ") => {
                format!("({} - {} : {})", sub(a)?, sub(b)?, ty(typ)?)
            }
            ("¬", [a]) => format!(r"(\neg {})", sub(a)?),
            ("^ 2", [a]) => format!("({}^{{2}})", sub(a)?),
            ("apply", [a, b]) => format!("{}({})", sub(a)?, sub(b)?),
            (_, [a, b]) => {
                let symbol = match op {
                    "=" | "<" | ">" | "+" | "-" => op,
                    "≥" => r"\ge",
                    "≠" => r"\ne",
                    "*" => r"\cdot",
                    "≤" => r"\le",
                    "∈" => r"\in",
                    "⊆" => r"\subseteq",
                    "∪" => r"\cup",
                    "∩" => r"\cap",
                    "∘" => r"\circ",
                    "∧" => r"\land",
                    "∨" => r"\lor",
                    "→" => r"\to",
                    "↔" => r"\leftrightarrow",
                    _ => return Err(fail()),
                };
                format!("({} {symbol} {})", sub(a)?, sub(b)?)
            }
            _ => return Err(fail()),
        };
        Ok(s)
    }
}
