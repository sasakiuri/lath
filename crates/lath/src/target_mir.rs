//! Build the source endpoint from typed MIR. Only a declaration's body or
//! statement enters this endpoint. No proof, token text or user command can
//! be spliced into the generated Lean program.

use crate::{correspondence::Target, mir, Error};
use serde_json::Value;
use std::collections::{HashMap, HashSet};

type Result<T> = std::result::Result<T, Error>;
type Scope<'a> = HashMap<&'a str, &'a str>;

fn invalid(what: &str) -> Error {
    Error::new(0, format!("correspondence.target: {what}"))
}

fn check(ok: bool, what: &str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(invalid(what))
    }
}

fn array(value: &Value) -> Result<&[Value]> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| invalid("missing MIR array"))
}

fn text(value: &Value) -> Result<&str> {
    value.as_str().ok_or_else(|| invalid("missing MIR string"))
}

/// Qualify a previously selected library constant. Exported projections
/// are aliases in Lean's open namespace, not constants at the root.
pub(crate) fn library(name: &str) -> String {
    match name {
        "rfl" => name.to_owned(),
        "mul_zero" | "zero_mul" => format!("_root_.MulZeroClass.{name}"),
        _ => format!("_root_.{name}"),
    }
}

// Each dot separates Lean name components. Quoting the entire path
// would declare a different constant whose one component contains dots.
pub(crate) fn quoted(name: &str) -> String {
    format!("«{}»", name.replace('.', "».«"))
}

pub(crate) fn name(row: &Value) -> Result<&str> {
    let s = text(&row["name"])?;
    let claim =
        row["kind"] == "declaration" && matches!(row["form"].as_str(), Some("lemma" | "theorem"));
    check(
        (claim || !s.contains('.'))
            && s.split('.').all(|part| {
                let mut bytes = part.bytes();
                bytes.next().is_some_and(|c| c.is_ascii_alphabetic())
                    && bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
            }),
        "invalid identifier",
    )?;
    Ok(s)
}

pub(crate) fn ty(t: &str) -> Result<&str> {
    match t {
        "Prop" => Ok(t),
        _ if mir::scalar_domain(t) => Ok(t),
        _ if t.split_once(" → ").is_some_and(|(a, b)| {
            mir::scalar_domain(a) && (mir::scalar_domain(b) || b == "Prop")
        }) =>
        {
            Ok(t)
        }
        "Set ℕ" => Ok("_root_.Set ℕ"),
        "Set ℤ" => Ok("_root_.Set ℤ"),
        "Set ℚ" => Ok("_root_.Set ℚ"),
        "Set ℝ" => Ok("_root_.Set ℝ"),
        _ => Err(invalid("unsupported type")),
    }
}

pub(crate) struct Graph<'a> {
    owners: HashMap<&'a str, &'a str>,
    nodes: HashMap<&'a str, &'a Value>,
    edges: HashMap<(&'a str, &'a str), Vec<&'a str>>,
    spans: HashMap<&'a str, [usize; 2]>,
}

impl<'a> Graph<'a> {
    pub(crate) fn new(mir: &'a Value) -> Result<Self> {
        check(
            mir["format"] == "lath.mir"
                && mir["version"] == 2
                && mir["edgeVersion"] == 1
                && mir["grammar"] == 1
                && mir["catalog"] == 1
                && mir["production"] == "document"
                && array(&mir["errors"])?.is_empty(),
            "expected a standalone MIR v2 document",
        )?;
        check(
            mir.get("extensions") == mir::extensions(array(&mir["nodes"])?).as_ref(),
            "unknown or missing manuscript extension",
        )?;
        let mut nodes = HashMap::new();
        for row in array(&mir["nodes"])? {
            check(
                nodes.insert(text(&row["id"])?, row).is_none(),
                "duplicate MIR identity",
            )?;
            match text(&row["kind"])? {
                "module" => return Err(invalid("unsupported module dependency")),
                "paper" if row["form"] == "equation" => return Err(invalid("unsupported display")),
                _ => (),
            }
        }
        let mut edges = HashMap::<_, Vec<_>>::new();
        let mut bindings = HashSet::new();
        let mut owners = HashMap::new();
        for edge in array(&mir["edges"])? {
            let from = text(&edge["from"])?;
            let role = text(&edge["role"])?;
            let to = text(&edge["to"])?;
            if role == "binds" {
                check(
                    bindings.insert(to) && nodes.contains_key(from),
                    "invalid binding edge",
                )?;
            }
            // Follow ownership, never references, context or written goals.
            // An omitted calculation endpoint belongs to the preceding link
            // even when the next link also has a left edge to the same term.
            if matches!(
                role,
                "binds"
                    | "body"
                    | "conclusion"
                    | "proposition"
                    | "step"
                    | "branch"
                    | "reason"
                    | "operand"
                    | "expression"
                    | "witness"
                    | "left"
                    | "right"
            ) {
                owners.entry(to).or_insert(from);
            }
            edges.entry((from, role)).or_default().push(to);
        }
        // Unused assumptions and parameters still change the target. Their
        // presence cannot be inferred just by following expression references.
        for (&id, row) in &nodes {
            check(
                (row["kind"] == "binder") == bindings.remove(id),
                "missing or invalid binder",
            )?;
        }
        check(bindings.is_empty(), "dangling binder identity")?;
        // The wrapper includes the optional visibility keyword. The semantic
        // declaration originates at its last child, after that keyword.
        let mut spans = HashMap::new();
        for syntax in array(&mir["syntax"])? {
            if syntax["kind"] == "declaration" {
                let origin = text(
                    array(&syntax["children"])?
                        .last()
                        .ok_or_else(|| invalid("missing declaration"))?,
                )?;
                let span: [usize; 2] = serde_json::from_value(syntax["span"].clone())
                    .map_err(|_| invalid("invalid declaration span"))?;
                check(
                    span[0] < span[1] && spans.insert(origin, span).is_none(),
                    "invalid declaration origin",
                )?;
            }
        }
        Ok(Self {
            owners,
            nodes,
            edges,
            spans,
        })
    }

    pub(crate) fn row(&self, id: &str) -> Result<&'a Value> {
        self.nodes
            .get(id)
            .copied()
            .ok_or_else(|| invalid("unknown MIR identity"))
    }

    pub(crate) fn targets(&self, id: &'a str, role: &'static str) -> &[&'a str] {
        self.edges.get(&(id, role)).map_or(&[], Vec::as_slice)
    }

    pub(crate) fn one(&self, id: &'a str, role: &'static str) -> Result<&'a str> {
        match self.targets(id, role) {
            [key] => Ok(key),
            _ => Err(invalid(&format!("expected one {role} edge"))),
        }
    }

    pub(crate) fn owner(&self, id: &str) -> Result<&'a str> {
        self.owners
            .get(id)
            .copied()
            .ok_or_else(|| invalid("missing MIR owner"))
    }

    // Replay the lexical context that existed when this expression was
    // written. A same-spelled variable in a sibling branch cannot supply a
    // reference. Names introduced by a choice enter only subsequent steps.
    pub(crate) fn proof_expression(&self, mir: &'a Value, id: &str) -> Result<String> {
        let row = self.row(id)?;
        let id = text(&row["id"])?;
        let mut cursor = id;
        let mut step = None;
        let mut premise = None;
        let mut quantifiers = vec![];
        let mut seen = HashSet::new();
        loop {
            check(seen.insert(cursor), "cyclic MIR ownership")?;
            cursor = self.owner(cursor)?;
            let parent = self.row(cursor)?;
            match text(&parent["kind"])? {
                "declaration" => break,
                "step" if step.is_none() => step = Some(cursor),
                "binder" => premise = Some(cursor),
                "expression" if matches!(parent["op"].as_str(), Some("∀" | "∃")) => {
                    quantifiers.push(self.one(cursor, "binds")?);
                }
                "step" | "reason" | "expression" | "branch" => (),
                _ => return Err(invalid("unsupported expression owner")),
            }
        }
        let mut scope = Scope::new();
        for decl in array(&mir["nodes"])?
            .iter()
            .filter(|n| n["kind"] == "declaration")
        {
            let earlier = text(&decl["id"])?;
            if earlier == cursor {
                break;
            }
            check(
                scope.insert(name(decl)?, earlier).is_none(),
                "duplicate declaration",
            )?;
        }
        let locals = match step {
            Some(s) => self.targets(s, "context"),
            None => self.targets(cursor, "binds"),
        };
        for &key in locals {
            if Some(key) == premise {
                break;
            }
            self.bind(key, &mut scope)?;
        }
        for key in quantifiers.into_iter().rev() {
            self.bind(key, &mut scope)?;
        }
        self.expression(id, &mut scope, text(&row["type"])?)
    }

    fn bind(&self, id: &'a str, scope: &mut Scope<'a>) -> Result<(&'a str, &'a str)> {
        let row = self.row(id)?;
        check(
            row["kind"] == "binder" && row["status"] == "resolved",
            "unresolved binder",
        )?;
        let key = name(row)?;
        check(scope.insert(key, id).is_none(), "binder capture")?;
        Ok((key, text(&row["type"])?))
    }

    fn expression(&self, id: &'a str, scope: &mut Scope<'a>, expected: &str) -> Result<String> {
        check(
            self.row(id)?["type"] == expected,
            "wrong body or proposition type",
        )?;
        self.term(id, scope, &mut HashSet::new(), 0)
    }

    fn term(
        &self,
        id: &'a str,
        scope: &mut Scope<'a>,
        seen: &mut HashSet<&'a str>,
        depth: usize,
    ) -> Result<String> {
        check(
            depth < 128 && seen.insert(id),
            "cyclic, shared or too deep expression",
        )?;
        let row = self.row(id)?;
        check(
            row["kind"] == "expression" && row["status"] == "resolved",
            "unresolved expression",
        )?;
        let op = text(&row["op"])?;
        let t = text(&row["type"])?;
        ty(t)?;
        check(
            row["expected"].is_null() || row["expected"] == t,
            "inconsistent expected type",
        )?;
        let args = self.targets(id, "operand");
        check(
            array(&row["args"])?
                .iter()
                .map(Value::as_str)
                .eq(args.iter().copied().map(Some)),
            "inconsistent operand identities",
        )?;
        if op == "reference" {
            let key = self.one(id, "refers")?;
            let target = self.row(key)?;
            let n = name(target)?;
            check(
                args.is_empty()
                    && row["ref"] == key
                    && row["value"] == n
                    && scope.get(n) == Some(&key)
                    && target["type"] == t,
                "inconsistent or inaccessible reference",
            )?;
            return Ok(format!("«{n}»"));
        }
        if op == "number" {
            let digits = text(&row["value"])?;
            check(
                args.is_empty()
                    && mir::scalar_domain(t)
                    && !digits.is_empty()
                    && digits.bytes().all(|b| b.is_ascii_digit()),
                "invalid numeral",
            )?;
            return Ok(format!("({digits} : {t})"));
        }
        if op == "annotate" {
            let arg = self.one(id, "operand")?;
            check(
                mir::scalar_domain(t) && row["value"] == t && self.row(arg)?["type"] == t,
                "invalid scalar annotation",
            )?;
            let body = self.term(arg, scope, seen, depth + 1)?;
            return Ok(format!("({body} : {t})"));
        }

        let mut inputs = Vec::new();
        let mut binder = None;
        if matches!(op, "∀" | "∃") {
            let key = self.one(id, "binds")?;
            check(
                row["binder"] == key && self.row(key)?["role"] == "quantifier",
                "inconsistent quantifier identity",
            )?;
            let (n, domain) = self.bind(key, scope)?;
            inputs.push(domain);
            binder = Some((n, domain));
        }
        for arg in args {
            inputs.push(text(&self.row(arg)?["type"])?);
        }
        let structure = self.row(self.one(id, "structure")?)?;
        check(
            mir::signature(op, &inputs).as_deref() == Some(t)
                && structure["kind"] == "structure"
                && structure["signature"] == row["signature"]
                && array(&row["signature"])?
                    .iter()
                    .map(Value::as_str)
                    .eq(std::iter::once(op)
                        .chain(inputs)
                        .chain(std::iter::once(t))
                        .map(Some)),
            "unsupported or inconsistent catalog signature",
        )?;
        let parts = args
            .iter()
            .map(|arg| self.term(arg, scope, seen, depth + 1))
            .collect::<Result<Vec<_>>>()?;
        let code = match (op, parts.as_slice(), binder) {
            ("∀" | "∃", [body], Some((n, domain))) => {
                scope.remove(n);
                format!("({op} («{n}» : {domain}), {body})")
            }
            ("⊥", [], None) => "_root_.False".to_owned(),
            ("¬", [a], None) => format!("(¬ {a})"),
            ("↑" | "↑ℤ" | "↑ℚ", [a], None) => format!("(↑{a} : {t})"),
            ("neg", [a], None) => format!("(-{a})"),
            ("max", [a, b], None) => format!("(_root_.Max.max {a} {b})"),
            ("abs", [a], None) => format!("(|{a}|)"),
            ("^ 2", [a], None) => format!("({a} ^ (2 : ℕ))"),
            ("apply", [f, x], None) => format!("({f} {x})"),
            (
                "+" | "-" | "*" | "/" | "=" | "≠" | "<" | "≤" | "∈" | "⊆" | "∩" | "∪" | "∘" | "∧"
                | "∨" | "→" | "↔",
                [a, b],
                None,
            ) => format!("({a} {op} {b})"),
            _ => return Err(invalid("unsupported operation")),
        };
        Ok(code)
    }

    fn definition(&self, id: &'a str, scope: &mut Scope<'a>, result: &str) -> Result<String> {
        let body = self.one(id, "body")?;
        match self.targets(id, "binds") {
            [] if mir::scalar_domain(result) => self.expression(body, scope, result),
            [arg] => {
                let (n, domain) = self.bind(arg, scope)?;
                check(mir::scalar_domain(domain), "unsupported parameter domain")?;
                match text(&self.row(arg)?["role"])? {
                    "set_element" if result == format!("Set {domain}") => {
                        let predicate = self.expression(body, scope, "Prop")?;
                        Ok(format!(
                            "(_root_.setOf (fun («{n}» : {domain}) => {predicate}))"
                        ))
                    }
                    "parameter" => {
                        let output = result
                            .strip_prefix(&format!("{domain} → "))
                            .ok_or_else(|| invalid("invalid function domain"))?;
                        let value = self.expression(body, scope, output)?;
                        Ok(format!("(fun («{n}» : {domain}) => {value})"))
                    }
                    _ => Err(invalid("unsupported definition binder")),
                }
            }
            _ => Err(invalid("unsupported definition form")),
        }
    }

    fn statement(&self, id: &'a str, scope: &mut Scope<'a>) -> Result<String> {
        let mut binders = Vec::new();
        let mut premises = false;
        for arg in self.targets(id, "binds") {
            let binder = self.row(arg)?;
            let typ = match text(&binder["role"])? {
                "parameter" if !premises => ty(text(&binder["type"])?)?.to_owned(),
                "premise" if binder["type"] == "Proof" => {
                    premises = true;
                    let proposition = self.one(arg, "proposition")?;
                    check(binder["proposition"] == proposition, "inconsistent premise")?;
                    self.expression(proposition, scope, "Prop")?
                }
                _ => return Err(invalid("unsupported statement binder")),
            };
            let (n, _) = self.bind(arg, scope)?;
            binders.push(match binder.get("implicit") {
                None => format!("(«{n}» : {typ})"),
                Some(Value::Bool(true)) if !premises && mir::scalar_domain(typ.as_str()) => {
                    format!("{{«{n}» : {typ}}}")
                }
                _ => return Err(invalid("invalid binder visibility")),
            });
        }
        let goal = self.expression(self.one(id, "conclusion")?, scope, "Prop")?;
        if binders.is_empty() {
            Ok(goal)
        } else {
            Ok(format!("(∀ {}, {goal})", binders.join(" ")))
        }
    }
}

pub(crate) enum Body {
    Definition(String),
    Statement(String),
}

pub(crate) struct Declaration<'a> {
    pub(crate) id: &'a str,
    pub(crate) name: &'a str,
    pub(crate) visibility: &'a str,
    pub(crate) span: [usize; 2],
    pub(crate) body: Body,
}

// The comparison endpoint and the proof emitter share exactly these
// checked declarations. Only their treatment of a claim differs.
pub(crate) fn declarations<'a>(graph: &Graph<'a>, mir: &'a Value) -> Result<Vec<Declaration<'a>>> {
    let mut globals = Scope::new();
    let mut targets = vec![];
    for decl in array(&mir["nodes"])?
        .iter()
        .filter(|n| n["kind"] == "declaration")
    {
        let id = text(&decl["id"])?;
        let n = name(decl)?;
        let visibility = text(&decl["visibility"])?;
        check(
            matches!(visibility, "private" | "public") && decl["status"] == "unchecked",
            "invalid declaration",
        )?;
        let span = *graph
            .spans
            .get(text(&decl["origin"])?)
            .ok_or_else(|| invalid("missing declaration span"))?;
        let mut scope = globals.clone();
        check(globals.insert(n, id).is_none(), "duplicate declaration")?;
        let body = match text(&decl["form"])? {
            "definition" => {
                let t = text(&decl["type"])?;
                let typ = ty(t)?;
                let body = graph.definition(id, &mut scope, t)?;
                Body::Definition(format!("noncomputable def «{n}» : {typ} := {body}"))
            }
            "lemma" | "theorem" if decl["type"] == "Proof" => {
                Body::Statement(graph.statement(id, &mut scope)?)
            }
            _ => return Err(invalid("unsupported declaration form")),
        };
        targets.push(Declaration {
            id,
            name: n,
            visibility,
            span,
            body,
        });
    }
    check(
        !targets.is_empty() && targets.len() == graph.spans.len(),
        "missing declaration targets",
    )?;
    Ok(targets)
}

pub(crate) fn render(resolution: &Value) -> Result<Vec<Target>> {
    let mir = &resolution["mir"];
    let graph = Graph::new(mir)?;
    Ok(declarations(&graph, mir)?
        .into_iter()
        .map(|decl| {
            let (kind, code) = match decl.body {
                Body::Definition(code) => ("def", code),
                Body::Statement(statement) => (
                    "theorem",
                    format!(
                        "theorem {} : ({statement}) → ({statement}) := fun h => @h",
                        quoted(decl.name)
                    ),
                ),
            };
            Target {
                name: decl.name.to_owned(),
                kind: kind.to_owned(),
                visibility: decl.visibility.to_owned(),
                span: decl.span,
                code,
            }
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn resolve(source: &str) -> Value {
        mir::resolve(source, "Source").unwrap()
    }

    #[test]
    fn ordered_definitions_and_claims_retain_names_types_and_ranges() {
        let preface = "title \"An example\"\r\n";
        let first = "private define base : ℕ = 2\r\n";
        let second = "define lift(n : ℕ) : ℝ = (↑(n + base) : ℝ)\n";
        let third = "theorem bound\nlet x, y : ℕ\nassume h : x < y\nassume k : y ≤ base\nshow lift x ≤ lift y\nproof\nby ?pending\nend";
        let source = format!("{preface}{first}{second}{third}");
        let rows = render(&resolve(&source)).unwrap();
        assert_eq!(rows.len(), 3);
        for (i, raw) in [first, second, third].into_iter().enumerate() {
            let [start, end] = rows[i].span;
            assert_eq!(&source[start..end], raw);
        }
        assert_eq!(rows[0].visibility, "private");
        assert_eq!(rows[1].visibility, "public");
        assert_eq!(rows[0].kind, "def");
        assert_eq!(rows[0].name, "base");
        assert_eq!(rows[0].code, "noncomputable def «base» : ℕ := (2 : ℕ)");
        assert_eq!(
            rows[1].code,
            "noncomputable def «lift» : ℕ → ℝ := (fun («n» : ℕ) => (↑(«n» + «base») : ℝ))"
        );
        assert_eq!(rows[2].kind, "theorem");
        assert_eq!(rows[2].code,"theorem «bound» : ((∀ («x» : ℕ) («y» : ℕ) («h» : («x» < «y»)) («k» : («y» ≤ «base»)), ((«lift» «x») ≤ («lift» «y»)))) → ((∀ («x» : ℕ) («y» : ℕ) («h» : («x» < «y»)) («k» : («y» ≤ «base»)), ((«lift» «x») ≤ («lift» «y»)))) := fun h => @h");
    }

    #[test]
    fn sets_predicates_and_quantified_formulas_use_distinct_typed_operations() {
        let source = concat!(
            "define nonzero(x : ℝ) : Prop = ¬ x = 0\n",
            "define points : Set ℝ = {x | nonzero x}\n",
            "lemma sets\nlet A, B : Set ℝ\nlet P : Prop\n",
            "show (A ∩ points ⊆ B ∪ points ∧ P) ↔ (∀ x : ℝ, nonzero x → x ∈ points ∨ ⊥)\n",
            "proof\nby ?open\nend\n",
            "lemma composition\nlet f : ℕ → ℝ\nlet g : ℝ → ℕ\nlet R : ℕ → Prop\n",
            "show ∃ x : ℕ, R x ∧ (f ∘ g) (f x) = (f x × 2) ^ 2\nproof\nby ?open\nend\n",
        );
        let rows = render(&resolve(source)).unwrap();
        assert_eq!(
            rows[0].code,
            "noncomputable def «nonzero» : ℝ → Prop := (fun («x» : ℝ) => (¬ («x» = (0 : ℝ))))"
        );
        assert_eq!(rows[1].code,"noncomputable def «points» : _root_.Set ℝ := (_root_.setOf (fun («x» : ℝ) => («nonzero» «x»)))");
        assert!(rows[2].code.contains("(((«A» ∩ «points») ⊆ («B» ∪ «points»)) ∧ «P») ↔ (∀ («x» : ℝ), ((«nonzero» «x») → ((«x» ∈ «points») ∨ _root_.False)))"));
        assert!(rows[3].code.contains("(∃ («x» : ℕ), ((«R» «x») ∧ (((«f» ∘ «g») («f» «x»)) = (((«f» «x») * (2 : ℝ)) ^ (2 : ℕ)))))"));
    }

    #[test]
    fn unsupported_or_incomplete_targets_fail_closed() {
        for source in [
            "import A\ndefine n : ℕ = 0",
            "export n\ndefine n : ℕ = 0",
            "module A\ndefine n : ℕ = 0",
            "equation e : (0 : ℕ) = 0\ndefine n : ℕ = 0",
            "axiom a\nshow ⊥\nend",
            "conjecture c\nshow ⊥\nend",
            "prose \"No declarations\"",
            "define n : ℕ = missing",
            "define n : ℕ = (0 : ℝ)",
            "define n : ℕ = 0\ndefine n : ℕ = 1",
            "define n : ℕ =",
        ] {
            assert!(render(&resolve(source)).is_err(), "{source}");
        }
    }

    #[test]
    fn unused_premises_and_limits_cannot_disappear() {
        let mut report =
            resolve("lemma t\nassume h : ⊥\nshow (0 : ℕ) = 0\nproof\nby reflexivity\nend");
        assert!(render(&report).unwrap()[0]
            .code
            .contains("(«h» : _root_.False)"));
        report["mir"]["edges"]
            .as_array_mut()
            .unwrap()
            .retain(|e| e["role"] != "binds");
        assert!(render(&report).is_err());

        let long = format!("define n : ℕ = {}1", "1 + ".repeat(200));
        let report = resolve(&long);
        assert!(report["mir"].is_object());
        assert!(render(&report).is_err());
    }

    #[test]
    fn identities_and_structure_evidence_are_required_without_splicing_source_text() {
        let mut report = resolve("define inc(n : ℕ) = n + (1 : ℕ)\n");
        let good = render(&report).unwrap();
        assert!(good[0].code.ends_with("(«n» + ((1 : ℕ) : ℕ)))"));
        report["mir"]["tokens"] = json!([{"text":"#eval bogus"}]);
        assert_eq!(render(&report).unwrap()[0].code, good[0].code);
        for (selector, value, field, bad) in [
            ("kind", "declaration", "name", "x»\n#eval bogus"),
            ("kind", "binder", "type", "Lean.Name"),
            ("op", "number", "value", "0)\n#eval bogus"),
            ("op", "reference", "ref", "wrong"),
            ("op", "reference", "value", "wrong"),
            ("op", "+", "op", "unsupported"),
            ("op", "+", "status", "unknown"),
            ("op", "+", "signature", "missing"),
            ("op", "annotate", "value", "ℝ"),
        ] {
            let mut altered = report.clone();
            let row = altered["mir"]["nodes"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|n| n[selector] == value)
                .unwrap();
            row[field] = json!(bad);
            assert!(render(&altered).is_err(), "{value}.{field}");
        }
        for role in ["body", "binds", "refers", "operand", "structure"] {
            let mut altered = report.clone();
            altered["mir"]["edges"]
                .as_array_mut()
                .unwrap()
                .retain(|e| e["role"] != role);
            assert!(render(&altered).is_err(), "{role}");
        }
    }
}
