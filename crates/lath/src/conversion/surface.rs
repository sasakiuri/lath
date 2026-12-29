//! Recover just the accepted T01 syntax. The spelling of a declaration or
//! proof is never forwarded as a command. Reconstruction uses the validated
//! token intervals and proof boundaries, then goes back through the full
//! Lath parser and independent checker.

use serde::Serialize;
use serde_json::Value;

type Span = [usize; 2];
type Words<'a> = Vec<&'a str>;

#[derive(Serialize)]
struct Binding<'a> {
    span: Span,
    names: Words<'a>,
    domain: Words<'a>,
    premise: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    implicit: bool,
}

#[derive(Serialize)]
struct Step<'a> {
    kind: &'a str,
    span: Span,
    words: Words<'a>,
}

#[derive(Serialize)]
struct Declaration<'a> {
    kind: &'a str,
    name: &'a str,
    parameters: Vec<Binding<'a>>,
    conclusion: Words<'a>,
    steps: Vec<Step<'a>>,
}

/// A layout is generated only from an import accepted in this call. It is
/// not a public deserialization or execution format.
pub(super) struct Manuscript<'a>(Vec<Declaration<'a>>);

struct Tokens<'a>(Vec<(Span, &'a str)>);

fn span(s: &Value) -> Option<Span> {
    Some([s[0].as_u64()? as usize, s[1].as_u64()? as usize])
}

impl<'a> Tokens<'a> {
    fn read(input: &'a Value) -> Option<Self> {
        let source = input["source"].as_str()?;
        let mut all = vec![];
        for entry in input["mapping"].as_array()? {
            let s = span(&entry[0])?;
            let text = source.get(s[0]..s[1])?;
            let word = match text {
                "Max.max" => "max",
                "Real" => "ℝ",
                "Int" => "ℤ",
                "Rat" => "ℚ",
                "Nat" => "ℕ",
                "False" => "⊥",
                w => w
                    .strip_prefix('«')
                    .and_then(|x| x.strip_suffix('»'))
                    .unwrap_or(w),
            };
            all.push((s, word));
        }
        Some(Self(all))
    }

    fn words(&self, [start, end]: Span) -> Words<'a> {
        let i = self.0.partition_point(|(s, _)| s[0] < start);
        let j = self.0.partition_point(|(s, _)| s[1] <= end);
        let mut tokens = self.0.get(i..j).unwrap_or_default();
        let mut words = Vec::with_capacity(tokens.len());
        // Preserve the ascription in Lean through the kernel check. Bare
        // powers can select a different instance. The Lath square itself
        // always supplies a natural exponent when it is emitted again.
        while let Some(((_, first), rest)) = tokens.split_first() {
            words.push(*first);
            if *first == "^" {
                if let [(_, "("), (_, "2"), (_, ":"), (_, "ℕ"), (_, ")"), tail @ ..] = rest {
                    words.push("2");
                    tokens = tail;
                    continue;
                }
            }
            tokens = rest;
        }
        words
    }

    fn declaration(&self, decl: &'a Value) -> Option<Declaration<'a>> {
        let kind = decl["kind"].as_str()?;
        let name = decl["name"].as_str()?;
        let typ = span(&decl["typeSpan"])?;
        let header = self.words([span(&decl["span"])?[0], typ[0]]);
        let header = header.strip_prefix(&["noncomputable"]).unwrap_or(&header);
        let mut groups = header.strip_prefix(&[kind, name])?.strip_suffix(&[":"])?;
        let mut parameters = vec![];
        let end_of_header = self.0.partition_point(|(s, _)| s[0] < typ[0]);
        while !groups.is_empty() {
            let start = end_of_header.checked_sub(groups.len() + 1)?;
            let (left, rest) = groups.split_first()?;
            let close = match *left {
                "(" => ")",
                "{" => "}",
                _ => return None,
            };
            let colon = rest.iter().position(|s| *s == ":")?;
            let mut depth = 0;
            let end = rest.iter().position(|word| match *word {
                "(" => {
                    depth += 1;
                    false
                }
                token if token == close && depth == 0 => true,
                ")" => {
                    depth -= 1;
                    false
                }
                _ => false,
            })?;
            let domain = rest.get(colon + 1..end)?.to_vec();
            let premise = !matches!(*domain.first()?, "ℕ" | "ℤ" | "ℚ" | "ℝ" | "Set" | "Prop");
            parameters.push(Binding {
                span: [self.0.get(start)?.0[0], self.0.get(start + end + 1)?.0[1]],
                names: rest[..colon].to_vec(),
                domain,
                premise,
                implicit: *left == "{",
            });
            groups = &rest[end + 1..];
        }
        let mut steps = vec![];
        for row in decl["provenance"].as_array()? {
            let s = span(&row["span"])?;
            steps.push(Step {
                kind: row["kind"].as_str()?,
                span: s,
                words: self.words(s),
            });
        }
        Some(Declaration {
            kind,
            name,
            parameters,
            conclusion: self.words(typ),
            steps,
        })
    }
}

fn reason(words: &[&str], tactic: bool) -> Option<String> {
    if let ["by", "rw", "(", "occs", ":=", ".pos", "[", n, "]", ")", "[", args @ .., "]"] = words {
        let (h, direction) = match args {
            [h] => (h, ""),
            ["←", h] => (h, " in reverse"),
            _ => return None,
        };
        return Some(format!(
            "substitution using {h}{direction} at occurrence {n}"
        ));
    }
    if !matches!(words.first(), Some(&"Eq.symm" | &"abs_le_of_sq_le_sq")) {
        if let Some(reading) = crate::mir::scalar::reading(words) {
            return Some(reading);
        }
    }
    // A Lean tactic rfl and the term rfl can have different Core heads.
    // Even a successful tactic cannot silently substitute a different proof.
    Some(match words {
        [] => return None,
        ["rfl"] if tactic => "Lean Eq.refl _".into(),
        ["And.intro", p, q] | ["⟨", p, ",", q, "⟩"] => format!("conjunction {p} {q}"),
        ["And.left", p] => format!("first conjunct {p}"),
        ["And.right", p] => format!("second conjunct {p}"),
        ["Iff.mp", p] => format!("forward direction {p}"),
        ["Iff.mpr", p] => format!("backward direction {p}"),
        ["False.elim", p] => format!("falsity {p}"),
        [p] if !p.contains('.') && !crate::mir::is_library(p) => p.to_string(),
        _ => format!("Lean {}", words.join(" ")),
    })
}

impl Declaration<'_> {
    fn render(&self, choose: &mut impl FnMut(usize, String) -> String) -> Option<String> {
        if self.conclusion.contains(&"True") {
            return None;
        }
        let mut goal = vec![];
        let mut words = self.conclusion.as_slice();
        while let Some((&first, rest)) = words.split_first() {
            goal.push(first);
            if matches!(first, "∀" | "∃") {
                if let ["(", name, ":", domain, ")", ",", tail @ ..] = rest {
                    goal.extend([*name, ":", *domain, ","]);
                    words = tail;
                    continue;
                }
            }
            words = rest;
        }
        let goal = goal.join(" ");
        if self.kind == "def" {
            let parameter = match self.parameters.as_slice() {
                [] => String::new(),
                [p] => format!("({} : {})", p.names.first()?, p.domain.join(" ")),
                _ => return None,
            };
            let [body] = self.steps.as_slice() else {
                return None;
            };
            return Some(format!(
                "define {}{parameter} : {goal} = {}\n",
                self.name,
                body.words.join(" ")
            ));
        }
        let mut lines = vec![format!("{} {}", self.kind, self.name)];
        for binding in &self.parameters {
            let ty = binding.domain.join(" ");
            if binding.premise {
                for name in &binding.names {
                    lines.push(format!("  assume {name} : {ty}"));
                }
            } else {
                let keyword = if binding.implicit { "implicit" } else { "let" };
                lines.push(format!("  {keyword} {} : {ty}", binding.names.join(", ")));
            }
        }
        lines.push(format!("  show {goal}"));
        lines.push("proof".into());
        let mut branches = vec![];
        let mut depth = 1;
        let mut nested = false;
        for (index, step) in self.steps.iter().enumerate() {
            if nested && step.kind != "link" && self.steps[index - 1].kind == "link" {
                depth -= 1;
                lines.push(format!("{}end", "  ".repeat(depth)));
                nested = false;
            }
            let line = match (step.kind, step.words.as_slice()) {
                ("intro", ["intro", names @ ..]) => {
                    for name in names {
                        lines.push(format!("  take {name}"));
                    }
                    continue;
                }
                ("refine", ["refine", "⟨", term @ .., ",", "?_", "⟩"]) => {
                    format!("choose {}", term.join(" "))
                }
                ("have" | "subproof", ["have", name, ":", rest @ ..]) => {
                    let i = rest.iter().position(|w| *w == ":=")?;
                    let head = format!("have {name} : {}", rest[..i].join(" "));
                    if step.kind == "subproof" {
                        lines.push(format!("{}{head}", "  ".repeat(depth)));
                        lines.push(format!("{}proof", "  ".repeat(depth)));
                        nested = true;
                        depth += 1;
                        continue;
                    }
                    let why = evidence(&rest[i + 1..])?;
                    format!("{head} by {}", choose(index, why))
                }
                ("disjunction", ["apply", "Or.elim", h]) => {
                    branches = vec!["right".to_owned(), "left".to_owned()];
                    format!("cases {h}")
                }
                ("rcases", ["rcases", "lt_or_eq_of_le", h, "with", left, "|", right]) => {
                    branches = vec![
                        format!("equality {right}"),
                        format!("strict inequality {left}"),
                    ];
                    format!("cases {h}")
                }
                ("induction", ["induction", n, "with"]) => format!("induction {n}"),
                ("case", words) => {
                    let label = match words {
                        ["·"] => branches.pop()?,
                        ["·", "intro", name] => format!("{} {name}", branches.pop()?),
                        ["|", "zero", "=>"] => "zero".into(),
                        ["|", "succ", n, ih, "=>"] => format!("successor {n} {ih}"),
                        _ => return None,
                    };
                    lines.push(format!("  case {label}"));
                    depth = 2;
                    continue;
                }
                ("calc", ["calc"]) => "calculation".into(),
                ("link", words) => {
                    let i = words.iter().position(|w| *w == ":=")?;
                    let lhs = words[..i].strip_prefix(&["_"]).unwrap_or(&words[..i]);
                    let why = evidence(&words[i + 1..])?;
                    let chosen = choose(index, why);
                    // Let the normalizer reconstruct its own one-link calc.
                    // Extra ascriptions on the intermediate operands can
                    // change the instances chosen by Lean. Never combine
                    // distinct links or drop an intermediate equality.
                    if chosen == "algebraic normalization"
                        && index > 0
                        && self.steps[index - 1].kind == "calc"
                        && self.steps.get(index + 1).is_none_or(|s| s.kind != "link")
                    {
                        lines.pop()?;
                        format!("by {chosen}")
                    } else {
                        format!("  {} by {chosen}", lhs.join(" "))
                    }
                }
                ("rfl", args) => format!("by {}", choose(index, reason(args, true)?)),
                ("exact", ["exact", args @ ..]) | ("direct", args) => {
                    format!("by {}", choose(index, reason(args, false)?))
                }
                _ => return None,
            };
            lines.push(format!("{}{line}", "  ".repeat(depth)));
        }
        lines.push("end\n".into());
        Some(lines.join("\n"))
    }
}

fn evidence(words: &[&str]) -> Option<String> {
    match words {
        ["by", "rw", ..] => reason(words, false),
        ["by", "exact", args @ ..] => reason(args, false),
        ["by", args @ ..] => reason(args, true),
        args => reason(args, false),
    }
}

impl<'a> Manuscript<'a> {
    pub(super) fn read(input: &'a Value) -> Option<Self> {
        let tokens = Tokens::read(input)?;
        input["declarations"]
            .as_array()?
            .iter()
            .map(|decl| tokens.declaration(decl))
            .collect::<Option<_>>()
            .map(Self)
    }

    pub(super) fn layout(&self, i: usize) -> Value {
        serde_json::json!(&self.0[i])
    }

    pub(super) fn render(&self) -> Result<String, usize> {
        self.render_with(|_, _, original| original)
            .map(|parts| parts.join("\n"))
    }

    pub(super) fn render_with(
        &self,
        mut choose: impl FnMut(usize, usize, String) -> String,
    ) -> Result<Vec<String>, usize> {
        let mut declarations = vec![];
        for (i, decl) in self.0.iter().enumerate() {
            declarations.push(
                decl.render(&mut |j, reason| choose(i, j, reason))
                    .ok_or(i)?,
            );
        }
        Ok(declarations)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_reading_of_a_square_retains_its_typed_lean_exponent() {
        let source="import Mathlib.Data.Real.Basic\n\ntheorem squareR (r : ℚ) : r ^ (2 : ℕ) = r * r := pow_two r\n";
        crate::lean_import::inspect(source).unwrap();
        for changed in ["(3 : ℕ)", "(2 : ℝ)", "(2 + 0 : ℕ)", "(2 : ℕ"] {
            let bad = source.replace("(2 : ℕ)", changed);
            assert!(crate::lean_import::inspect(&bad).is_err(), "{bad}");
        }
        let command = "r ^ (2 : ℕ)";
        let mapping = vec![
            ([0, 1], "r"),
            ([2, 3], "^"),
            ([4, 5], "("),
            ([5, 6], "2"),
            ([7, 8], ":"),
            ([9, 12], "ℕ"),
            ([12, 13], ")"),
        ];
        let tokens = Tokens(mapping);
        assert_eq!(tokens.words([0, command.len()]), ["r", "^", "2"]);
        assert_eq!(tokens.words([4, command.len()]), ["(", "2", ":", "ℕ", ")"]);
    }
}
