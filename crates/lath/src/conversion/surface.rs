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
                "Real" => "ℝ",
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
        self.0[i..]
            .iter()
            .take_while(|(s, _)| s[1] <= end)
            .map(|(_, w)| *w)
            .collect()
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
            let rest = groups.strip_prefix(&["("])?;
            let colon = rest.iter().position(|s| *s == ":")?;
            let mut depth = 0;
            let end = rest.iter().position(|word| match *word {
                "(" => {
                    depth += 1;
                    false
                }
                ")" if depth == 0 => true,
                ")" => {
                    depth -= 1;
                    false
                }
                _ => false,
            })?;
            let domain = rest.get(colon + 1..end)?.to_vec();
            let premise = !matches!(*domain.first()?, "ℕ" | "ℝ" | "Set" | "Prop");
            parameters.push(Binding {
                span: [self.0.get(start)?.0[0], self.0.get(start + end + 1)?.0[1]],
                names: rest[..colon].to_vec(),
                domain,
                premise,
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
                lines.push(format!("  let {} : {ty}", binding.names.join(", ")));
            }
        }
        lines.push(format!("  show {goal}"));
        lines.push("proof".into());
        let mut branches = vec![];
        let mut depth = 1;
        for (index, step) in self.steps.iter().enumerate() {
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
                    let why = match &words[i + 1..] {
                        ["by", "exact", args @ ..] => reason(args, false)?,
                        ["by", args @ ..] => reason(args, true)?,
                        args => reason(args, false)?,
                    };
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
