//! Recover editable mathematics from the restricted library emitter.
//! No files or Lean commands are evaluated. Re-emission is only a syntax
//! check. An independent project must still check the actual proof.

use super::{algebra, compile, failure, qualified, quote, valid_external};
use crate::{settings::sha256, Error};
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    module: String,
    code: String,
    #[serde(default)]
    aliases: BTreeMap<String, String>,
    // Only the spellings which Lean erases. Never accept a proposition,
    // argument, witness or branch as a hint.
    roles: Option<VecDeque<String>>,
}

fn local(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic())
        && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

fn name(s: &str) -> Option<String> {
    let value = s.strip_prefix('«')?.strip_suffix('»')?.replace("».«", ".");
    (valid_external(&value) && quote(&value) == s).then_some(value)
}

fn delimiter(ch: char) -> bool {
    "()[]{}‖⟨⟩,:".contains(ch) || ch.is_whitespace()
}

// Bare field syntax represents the chosen product or unit. The explicit
// application marker preserves a named projection, including a second law set.
fn projection(token: &str) -> Option<(String, &'static str, bool)> {
    let (owner, field) = token.rsplit_once('.')?;
    let explicit = owner.starts_with('@');
    let owner = name(owner.strip_prefix('@').unwrap_or(owner))?;
    if !local(&owner) {
        return None;
    }
    let (member, _, _, _) = algebra::MEMBERS
        .iter()
        .find(|(_, lean, ..)| *lean == field)?;
    if explicit && !matches!(*member, "operation" | "identity") {
        return None;
    }
    Some((owner, member, explicit))
}

#[derive(Clone)]
struct Line<'a> {
    rest: &'a str,
    aliases: &'a BTreeMap<String, String>,
}

impl<'a> Line<'a> {
    fn next(&mut self) -> Option<&'a str> {
        let rest = self.rest.trim_start();
        let ch = rest.chars().next()?;
        let size = if rest.starts_with(":=") {
            2
        } else if delimiter(ch) {
            ch.len_utf8()
        } else {
            rest.find(delimiter).unwrap_or(rest.len())
        };
        let (token, rest) = rest.split_at(size);
        self.rest = rest;
        Some(token)
    }

    fn eat(&mut self, literal: &str) -> bool {
        let mark = self.rest;
        if self.next() == Some(literal) {
            true
        } else {
            self.rest = mark;
            false
        }
    }

    fn need(&mut self, literal: &str) -> Option<()> {
        self.eat(literal).then_some(())
    }

    fn binder(&mut self) -> Option<String> {
        name(self.next()?).filter(|s| local(s))
    }

    fn structure(&mut self) -> Option<(bool, String, String)> {
        let active = self.eat("[");
        if !active {
            self.need("(")?;
        }
        let binding = self.binder()?;
        self.need(":")?;
        let class = self.next()?;
        let (structure, _) = algebra::STRUCTURES.iter().find(|(_, c)| *c == class)?;
        let carrier = self.binder()?;
        self.need(if active { "]" } else { ")" })?;
        Some((
            active,
            format!("  {structure} {binding} on {carrier}\n"),
            binding,
        ))
    }

    fn structures(&mut self) -> Option<String> {
        let mut block = self.clone();
        let mut chosen = None;
        let mut count = 0;
        let mut text = String::new();
        loop {
            let mut next = block.clone();
            let Some((active, line, name)) = next.structure() else {
                break;
            };
            if active {
                if chosen.is_some() {
                    return None;
                }
                chosen = Some(name);
            }
            count += 1;
            text.push_str(&line);
            block = next;
        }
        let selected = chosen?;
        if count > 1 {
            text.push_str(&format!("  use operation {selected}\n"));
        }
        self.rest = block.rest;
        Some(text)
    }

    fn atom(&mut self) -> Option<String> {
        let x = self.next()?;
        if let Some((owner, member, explicit)) = projection(x) {
            return match (member, explicit) {
                ("identity", false) => Some("1".to_owned()),
                ("operation", false) => None,
                _ => Some(format!("{owner}.{member}")),
            };
        }
        if let Some(path) = x.strip_prefix("_root_.") {
            return self.aliases.get(&name(path)?).cloned();
        }
        if matches!(x, "Type" | "Prop" | "ℕ" | "ℤ" | "ℚ" | "ℝ")
            || x.bytes().all(|c| c.is_ascii_digit())
        {
            return Some(x.to_owned());
        }
        name(x).filter(|s| local(s))
    }

    fn expr(&mut self, depth: usize) -> Option<String> {
        if depth > 64 {
            return None;
        }
        let d = depth + 1;
        if self.eat("‖") {
            let arg = self.expr(d)?;
            self.need("‖")?;
            return Some(format!("‖{arg}‖"));
        }
        if !self.eat("(") {
            return self.atom();
        }
        let mut lookahead = self.clone();
        let result = if matches!(
            lookahead.next().and_then(projection),
            Some((_, "operation", false))
        ) {
            // Re-emission checks the binder against the selected operation.
            self.rest = lookahead.rest;
            format!("{} * {}", self.expr(d)?, self.expr(d)?)
        } else if self.eat("_root_.Fin") {
            format!("Fin({})", self.expr(d)?)
        } else if self.eat("_root_.Finset.sum") {
            self.need("_root_.Finset.univ")?;
            self.need("(")?;
            self.need("fun")?;
            let index = self.binder()?;
            self.need(":")?;
            self.need("(")?;
            self.need("_root_.Fin")?;
            let upper = self.expr(d)?;
            self.need(")")?;
            self.need("=>")?;
            let summand = self.expr(d)?;
            self.need(")")?;
            format!("∑ {index} < {upper}, {summand}")
        } else if self.eat("fun") {
            let x = if self.eat("_") {
                "_".to_owned()
            } else {
                self.binder()?
            };
            self.need("=>")?;
            format!("{x} ↦ {}", self.expr(d)?)
        } else if self.eat("¬") {
            format!("¬ {}", self.expr(d)?)
        } else if let Some(q) = ["∀", "∃"].into_iter().find(|q| self.eat(q)) {
            let x = if self.eat("_") {
                "_".to_owned()
            } else {
                self.binder()?
            };
            if self.eat(",") {
                // Only contract the exact membership test on this binder.
                // Never drop an independent premise, or exchange ∧ with →.
                self.need("(")?;
                self.need("(")?;
                if self.binder()? != x {
                    return None;
                }
                self.need("∈")?;
                let set = self.expr(d)?;
                self.need(")")?;
                self.need(if q == "∀" { "→" } else { "∧" })?;
                let body = self.expr(d)?;
                self.need(")")?;
                format!("{q} {x} ∈ {set}, {body}")
            } else {
                self.need(":")?;
                let typ = self.expr(d)?;
                self.need(",")?;
                format!("{q} {x} : {typ}, {}", self.expr(d)?)
            }
        } else {
            let first = self.expr(d)?;
            if self.eat(")") {
                return Some(format!("({first})"));
            }
            let mut subscript = self.clone();
            if local(&first) && subscript.eat("(") && subscript.eat("_root_.Fin.mk") {
                self.rest = subscript.rest;
                let index = self.expr(d)?;
                let entry = if self.eat("(") {
                    self.need("_root_.of_decide_eq_true")?;
                    self.need("rfl")?;
                    self.need(")")?;
                    index
                } else {
                    format!("{index}, {}", self.binder()?)
                };
                self.need(")")?;
                format!("{first}[{entry}]")
            } else if self.eat("^") {
                self.need("2")?;
                format!("{first} ^ 2")
            } else if self.eat(":") {
                format!("({first} : {})", self.expr(d)?)
            } else {
                let mut operators = String::new();
                while let Some(op) = [
                    "→", "↔", "∨", "∧", "=", "≠", "<", "≤", ">", "≥", "∈", "⊆", "∩", "+", "-", "*",
                    "/", "•",
                ]
                .into_iter()
                .find(|op| self.eat(op))
                {
                    operators.push_str(&format!(" {op} {}", self.expr(d)?));
                }
                if operators.is_empty() {
                    let mut args = vec![self.expr(d)?];
                    while !self.eat(")") {
                        args.push(self.expr(d)?);
                    }
                    return Some(format!("{first}({})", args.join(", ")));
                }
                format!("{first}{operators}")
            }
        };
        self.need(")")?;
        Some(result)
    }

    fn conclusion(&mut self) -> Option<String> {
        if self.eat("⟨") {
            let mut fields = vec![self.expr(0)?];
            while self.eat(",") {
                fields.push(self.expr(0)?);
            }
            self.need("⟩")?;
            Some(format!("by construction {}", fields.join(", ")))
        } else if self.rest.ends_with(" : False)") {
            self.need("(")?;
            let a = self.atom()?;
            let b = self.atom()?;
            self.need(":")?;
            self.need("False")?;
            self.need(")")?;
            Some(format!("by contradiction {a} {b}"))
        } else {
            Some(format!("by {}", self.expr(0)?))
        }
    }
}

// Lean uses the same explicit binder for both data and assumptions.
// Keep neutral spellings unless the caller supplies a role for each one.
fn role(hints: &mut Option<VecDeque<String>>, data: &'static str) -> Option<&'static str> {
    let Some(roles) = hints else {
        return Some(data);
    };
    match roles.pop_front()?.as_str() {
        "assume" => Some("assume"),
        r if r == data => Some(data),
        _ => None,
    }
}

fn declaration(
    keyword: &str,
    input: &mut Line<'_>,
    hints: &mut Option<VecDeque<String>>,
    namespace: &str,
) -> Option<String> {
    let actual = name(input.next()?)?;
    let form = if keyword == "def" {
        "define"
    } else {
        "theorem"
    };
    let mut result = if let Some(alias) = input.aliases.get(&qualified(namespace, &actual)) {
        format!("{form} {alias} as \"{actual}\"\n")
    } else {
        format!("{form} {actual}\n")
    };
    while !input.eat(":") {
        if let Some(block) = input.structures() {
            result.push_str(&block);
            continue;
        }
        if input.eat("[") {
            result.push_str(&format!("  instance {}\n", input.expr(0)?));
            input.need("]")?;
            continue;
        }
        let (form, var, end) = if input.eat("{") {
            ("implicit", input.binder()?, "}")
        } else {
            input.need("(")?;
            if input.eat("_") {
                ("assume", "_".to_owned(), ")")
            } else {
                (role(hints, "let")?, input.binder()?, ")")
            }
        };
        input.need(":")?;
        let typ = input.expr(0)?;
        input.need(end)?;
        result.push_str(&format!("  {form} {var} : {typ}\n"));
    }
    let target = input.expr(0)?;
    input.need(":=")?;
    if keyword == "def" {
        result.push_str(&format!("  type {target}\n  value {}", input.expr(0)?));
    } else {
        input.need("by")?;
        result.push_str(&format!("  show {target}\nproof"));
    }
    Some(result)
}

fn proof(
    cmd: &str,
    input: &mut Line<'_>,
    hints: &mut Option<VecDeque<String>>,
    branches: &mut Vec<String>,
    pad: &str,
) -> Option<String> {
    let line = match cmd {
        "funext" => format!("pointwise {}", input.binder()?),
        "intro" => {
            let mut lines = vec![];
            while !input.rest.is_empty() {
                let form = role(hints, "take")?;
                lines.push(format!("{form} {}", input.binder()?));
            }
            lines.join(&format!("\n{pad}"))
        }
        "have" | "let" => {
            if input.eat(":=") {
                let form = if cmd == "have" { "use" } else { "let" };
                format!("{form} instance {}", input.expr(0)?)
            } else {
                let var = input.binder()?;
                input.need(":=")?;
                let op = if cmd == "have" { "by" } else { "=" };
                format!("{cmd} {var} {op} {}", input.expr(0)?)
            }
        }
        "obtain" => {
            input.need("⟨")?;
            let mut names = vec![input.binder()?];
            while input.eat(",") {
                names.push(input.binder()?);
            }
            input.need("⟩")?;
            input.need(":=")?;
            format!("obtain {} from {}", names.join(", "), input.expr(0)?)
        }
        "induction" => {
            let name = input.binder()?;
            input.need("using")?;
            input.need("_root_.Nat.rec")?;
            branches.push("case successor".to_owned());
            branches.push("case zero".to_owned());
            format!("induction {name}")
        }
        "case" => {
            let label = branches.pop()?;
            let line = match label.as_str() {
                "case zero" => {
                    input.need("zero")?;
                    label
                }
                "case successor" => {
                    input.need("succ")?;
                    format!("{label} {} {}", input.binder()?, input.binder()?)
                }
                _ => return None,
            };
            input.need("=>")?;
            line
        }
        "rcases" => {
            let scrutinee = input.expr(0)?;
            input.need("with")?;
            let left = input.binder()?;
            input.need("|")?;
            branches.push(format!("case right {}", input.binder()?));
            branches.push(format!("case left {left}"));
            format!("cases {scrutinee}")
        }
        "apply" if input.eat("Set.ext") => {
            input.need(";")?;
            input.need("intro")?;
            let element = input.binder()?;
            input.need(";")?;
            input.need("apply")?;
            input.need("Iff.intro")?;
            branches.push("backward".to_owned());
            branches.push("forward".to_owned());
            format!("by membership {element}")
        }
        "apply" => {
            input.need("And.intro")?;
            branches.push("second part".to_owned());
            branches.push("first part".to_owned());
            return Some(String::new());
        }
        "·" => {
            let label = branches.pop()?;
            if matches!(label.as_str(), "forward" | "backward") {
                input.need("intro")?;
                format!("{label} {}", input.binder()?)
            } else {
                label
            }
        }
        "exact" => input.conclusion()?,
        _ => return None,
    };
    Some(format!("{pad}{line}\n"))
}

impl Request {
    fn uses(&mut self) -> Option<(String, BTreeSet<String>)> {
        if !self.module.split('.').all(local)
            || self
                .aliases
                .iter()
                .any(|(k, v)| !valid_external(k) || !local(v) || v.len() > 128)
        {
            return None;
        }
        let mut busy = self.aliases.values().cloned().collect::<BTreeSet<_>>();
        let mut needed = BTreeSet::new();
        let mut namespace = None;
        let mut claims = BTreeSet::new();
        let mut line = Line {
            rest: &self.code,
            aliases: &self.aliases,
        };
        while let Some(token) = line.next() {
            if token == "namespace" {
                namespace = Some(name(line.next()?)?);
            } else if token == "section" {
                namespace = Some(String::new());
            } else if matches!(token, "theorem" | "def") {
                let actual = name(line.next()?)?;
                let full = qualified(namespace.as_deref()?, &actual);
                if !local(&actual) || self.aliases.contains_key(&full) {
                    needed.insert(full.clone());
                }
                if !claims.insert(full) {
                    return None;
                }
                busy.insert(actual);
            } else if algebra::STRUCTURES.iter().any(|(_, c)| *c == token) {
                continue;
            } else if let Some((owner, ..)) = projection(token) {
                busy.insert(owner);
            } else if matches!(
                token,
                "_root_.Fin"
                    | "_root_.Finset.sum"
                    | "_root_.Finset.univ"
                    | "_root_.Fin.mk"
                    | "_root_.Fin.instNatCast"
                    | "_root_.Fin.instOfNat"
                    | "_root_.of_decide_eq_true"
                    | "_root_.Nat.rec"
            ) {
                // These unquoted constants are accepted only in the exact
                // bounded expressions and natural induction, then re-emitted.
                continue;
            } else if let Some(global) = token.strip_prefix("_root_.") {
                needed.insert(name(global)?);
            } else if token.starts_with('«') {
                busy.insert(name(token)?);
            }
        }
        if self.aliases.keys().any(|key| !needed.contains(key)) {
            return None;
        }
        let mut i = 0;
        for external in needed {
            self.aliases.entry(external).or_insert_with(|| loop {
                i += 1;
                let alias = format!("item{i}");
                if busy.insert(alias.clone()) {
                    return alias;
                }
            });
        }
        Some((namespace?, claims))
    }

    fn source(&mut self) -> Option<String> {
        let (namespace, claims) = self.uses()?;
        let mut source = format!("module {}\n", self.module);
        let mut branches = Vec::new();
        let mut first = true;
        let mut lines = self.code.lines().peekable();
        while let Some(line) = lines.next() {
            let mut input = Line {
                rest: line,
                aliases: &self.aliases,
            };
            let cmd = if input.eat("noncomputable") {
                input.need("def")?;
                "def"
            } else {
                input.next()?
            };
            match cmd {
                "import" | "namespace" | "universe" => {
                    let path = name(input.next()?)?;
                    source.push_str(&format!("{cmd} {path}\n"));
                }
                "section" if namespace.is_empty() => source.push_str("namespace _\n"),
                "set_option" => {
                    input.need("autoImplicit")?;
                    input.need("false")?;
                }
                "attribute" => {
                    input.need("[")?;
                    input.need("-instance")?;
                    input.need("]")?;
                    if !input.eat("_root_.Fin.instNatCast") {
                        input.need("_root_.Fin.instOfNat")?;
                    }
                }
                "theorem" | "def" => {
                    if !branches.is_empty() {
                        return None;
                    }
                    if first {
                        first = false;
                        for (path, alias) in &self.aliases {
                            if claims.contains(path) {
                                continue;
                            }
                            source.push_str(&format!("use \"{path}\" as {alias}\n"));
                        }
                    } else {
                        source.push_str("end\n");
                    }
                    source.push('\n');
                    source.push_str(&declaration(cmd, &mut input, &mut self.roles, &namespace)?);
                    source.push('\n');
                }
                "calc" => {
                    let pad = &line[..line.len() - line.trim_start().len()];
                    if pad.len() > 128 {
                        return None;
                    }
                    source.push_str(&format!("{pad}calculation\n"));
                    let prefix = format!("{pad}  ");
                    let mut first_link = true;
                    while let Some(rest) = lines.peek().and_then(|s| s.strip_prefix(&prefix)) {
                        let mut row = Line {
                            rest,
                            aliases: &self.aliases,
                        };
                        let left = if first_link {
                            format!("{} ", row.expr(0)?)
                        } else {
                            row.need("_")?;
                            String::new()
                        };
                        row.need("=")?;
                        let right = row.expr(0)?;
                        row.need(":=")?;
                        let reason = row.expr(0)?;
                        if !row.rest.is_empty() {
                            return None;
                        }
                        source.push_str(&format!("{prefix}{left}= {right} by {reason}\n"));
                        if source.len() > 1_048_576 {
                            return None;
                        }
                        first_link = false;
                        lines.next();
                    }
                    if first_link {
                        return None;
                    }
                }
                "end" => {
                    if !namespace.is_empty() {
                        name(input.next()?)?;
                    }
                    source.push_str("end\n");
                }
                _ => {
                    let pad = &line[..line.len() - line.trim_start().len()];
                    if pad.len() > 128 {
                        return None;
                    }
                    source.push_str(&proof(
                        cmd,
                        &mut input,
                        &mut self.roles,
                        &mut branches,
                        pad,
                    )?);
                }
            }
            if !input.rest.is_empty() || source.len() > 1_048_576 {
                return None;
            }
        }
        if !branches.is_empty() || self.roles.as_ref().is_some_and(|r| !r.is_empty()) {
            return None;
        }
        Some(source)
    }
}

/// The module name is external to Lean source. Rebuild every other part
/// from the restricted text and require a byte-for-byte replay.
pub fn recover(request: &str) -> Result<Value, Error> {
    if request.len() > 2_097_152 {
        return Err(Error::new(0, "library import request too large"));
    }
    let mut request: Request =
        serde_json::from_str(request).map_err(|e| Error::new(0, e.to_string()))?;
    let mut rejected =
        failure(json!([{"code":"library.unsupported","span":[0,request.code.len()]}]));
    let digest = sha256(request.code.as_bytes());
    rejected["inputSHA256"] = json!(digest);
    if request.code.len() > 1_048_576 {
        return Ok(rejected);
    }
    let Some(source) = request.source() else {
        return Ok(rejected);
    };
    let mut result = compile(&source)?;
    let out = &result["emission"];
    if out["code"] != request.code || out["module"] != request.module {
        return Ok(rejected);
    }
    result["inputSHA256"] = json!(digest);
    result["source"] = json!(source);
    Ok(result)
}
