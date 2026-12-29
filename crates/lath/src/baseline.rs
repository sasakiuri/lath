//! Interpret mathematical declarations from the original concrete syntax.
//! This path shares only parsing with the compiler. It has its own lexical
//! environment, overload rules and closed mapping to Lean heads. A claim
//! is checked in type position via the identity P → P without proving P.

use crate::correspondence::Target;
use crate::parser::{self, Syntax};
use crate::Error;
use std::collections::BTreeMap;

type Checked<T> = Result<T, Error>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scalar {
    Natural,
    Integer,
    Rational,
    Real,
}

impl Scalar {
    fn lean(self) -> &'static str {
        match self {
            Self::Natural => "ℕ",
            Self::Integer => "ℤ",
            Self::Rational => "ℚ",
            Self::Real => "ℝ",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Type {
    Number(Scalar),
    Set(Scalar),
    // A missing scalar codomain denotes a unary predicate.
    Function(Scalar, Option<Scalar>),
    Prop,
    Evidence,
}

impl Type {
    fn lean(self) -> String {
        match self {
            Self::Number(d) => d.lean().into(),
            Self::Set(d) => format!("_root_.Set {}", d.lean()),
            Self::Function(d, r) => format!("{} → {}", d.lean(), r.map_or("Prop", Scalar::lean)),
            Self::Prop => "Prop".into(),
            Self::Evidence => unreachable!("proof names have no expression signature"),
        }
    }
}

// Numerals have two possible readings. Retain both until an enclosing
// operation, annotation, definition or scalar context forces one choice.
type Readings = Vec<(Type, String)>;

struct Interpreter<'a> {
    source: &'a str,
    syntax: &'a [Syntax],
    declared: BTreeMap<String, Type>,
    bound: Vec<(&'a str, Type)>,
}

fn protected(name: &str) -> bool {
    // Simple built-in proof names from the language's legacy vocabulary.
    // Qualified library names cannot be written as a single NAME.
    const NAMES: &str = "rfl le_refl lt_trans le_trans lt_of_le_of_lt lt_of_lt_of_le
        congr congrArg congrFun le_of_lt le_of_eq add_comm mul_comm add_assoc mul_assoc
        add_left_comm add_right_comm mul_left_comm mul_right_comm two_mul mul_two pow_two
        mul_add add_mul add_zero zero_add mul_one one_mul mul_zero zero_mul zero_lt_one
        zero_le_one lt_add_one lt_add_of_pos_right lt_add_of_pos_left le_add_of_nonneg_right
        le_add_of_nonneg_left add_le_add add_lt_add add_lt_add_of_le_of_lt add_lt_add_of_lt_of_le
        mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right mul_lt_mul_of_pos_left
        mul_lt_mul_of_pos_right add_pos add_nonneg mul_pos mul_nonneg sq_nonneg mul_self_nonneg
        le_abs_self abs_le_of_sq_le_sq";
    NAMES.split_ascii_whitespace().any(|id| id == name)
}

impl<'a> Interpreter<'a> {
    fn children(&self, id: usize) -> &'a [usize] {
        &self.syntax[id].children
    }

    fn kind(&self, id: usize) -> &str {
        self.syntax[id].kind
    }

    fn error(&self, id: usize, detail: &str) -> Error {
        Error::new(self.syntax[id].span[0], format!("baseline: {detail}"))
    }

    // Only read single terminals. In particular, comments, spacing, proof
    // syntax and paper text are never spliced into a Lean command.
    fn token(&self, mut id: usize) -> &'a str {
        while let [child] = self.children(id) {
            id = *child;
        }
        let [start, end] = self.syntax[id].span;
        assert!(self.children(id).is_empty());
        &self.source[start..end]
    }

    fn domain(&self, id: usize) -> Scalar {
        match self.token(id) {
            "ℕ" => Scalar::Natural,
            "ℤ" => Scalar::Integer,
            "ℚ" => Scalar::Rational,
            "ℝ" => Scalar::Real,
            _ => unreachable!("domain from the manuscript grammar"),
        }
    }

    fn annotation(&self, id: usize) -> Type {
        use Type::*;
        let sig = self.children(id)[1];
        if self.kind(sig) == "domain" {
            return Number(self.domain(sig));
        }
        match self.children(sig) {
            [p] if self.kind(*p) == "domain" => Number(self.domain(*p)),
            [_] => Prop,
            [d, c] if self.kind(*d) == "domain" => {
                let r = self.children(*c)[1];
                Function(
                    self.domain(*d),
                    (self.kind(r) == "domain").then(|| self.domain(r)),
                )
            }
            [_, d] => Set(self.domain(*d)),
            _ => unreachable!("signature from the manuscript grammar"),
        }
    }

    fn fresh(&self, id: usize) -> Checked<&'a str> {
        let name = self.token(id);
        if self.kind(id) != "NAME"
            || protected(name)
            || self.declared.contains_key(name)
            || self.bound.iter().any(|(other, _)| *other == name)
        {
            return Err(self.error(id, "duplicate or protected name"));
        }
        Ok(name)
    }

    fn bind(&mut self, id: usize, typ: Type) -> Checked<&'a str> {
        let name = self.fresh(id)?;
        self.bound.push((name, typ));
        Ok(name)
    }

    fn reference(&self, id: usize) -> Checked<Readings> {
        let [name] = self.children(id) else {
            return Err(self.error(id, "qualified reference requires a locked module"));
        };
        let name = self.token(*name);
        let (typ, code) = if let Some((_, ty)) = self.bound.iter().rev().find(|(n, _)| *n == name) {
            (*ty, format!("«{name}»"))
        } else if let Some(ty) = self.declared.get(name) {
            (*ty, format!("_root_.«{name}»"))
        } else {
            return Err(self.error(id, "unbound mathematical reference"));
        };
        if typ == Type::Evidence {
            return Err(self.error(id, "proof used as a mathematical expression"));
        }
        Ok(vec![(typ, code)])
    }

    fn expected(&mut self, id: usize, typ: Type) -> Checked<String> {
        let mut readings = self.read(id)?.into_iter().filter(|(ty, _)| *ty == typ);
        match (readings.next(), readings.next()) {
            (Some((_, code)), None) => Ok(code),
            _ => Err(self.error(id, "expected a unique expression of the declared type")),
        }
    }

    fn combine(&self, id: usize, op: &str, left: Readings, right: Readings) -> Checked<Readings> {
        use Type::*;
        let mut results = vec![];
        for (l, x) in &left {
            for (r, y) in &right {
                let call = |head: &str| format!("(_root_.{head} {x} {y})");
                let value = match (op, *l, *r) {
                    ("apply", Function(a, r), Number(b)) if a == b => {
                        (r.map_or(Prop, Number), format!("({x} {y})"))
                    }
                    ("∘", Function(a, Some(b)), Function(c, Some(d))) if a == d => {
                        (Function(c, Some(b)), call("Function.comp"))
                    }
                    ("∈", Number(a), Set(b)) if a == b => {
                        (Prop, format!("(_root_.Membership.mem {y} {x})"))
                    }
                    ("∩", Set(a), Set(b)) if a == b => (*l, call("Inter.inter")),
                    ("∪", Set(a), Set(b)) if a == b => (*l, call("Union.union")),
                    ("⊆", Set(a), Set(b)) if a == b => (Prop, call("HasSubset.Subset")),
                    ("=", Number(_) | Set(_) | Function(_, Some(_)), _) if l == r => {
                        (Prop, call("Eq"))
                    }
                    ("-", Number(a), Number(b)) if a == b => (*l, call("HSub.hSub")),
                    ("≠", Number(a), Number(b)) if a == b => (Prop, call("Ne")),
                    ("/", Number(Scalar::Rational | Scalar::Real), _) if l == r => {
                        (*l, call("HDiv.hDiv"))
                    }
                    ("+", Number(a), Number(b)) if a == b => (*l, call("HAdd.hAdd")),
                    ("*" | "·" | "×", Number(a), Number(b)) if a == b => (*l, call("HMul.hMul")),
                    ("≤" | "<=", Number(a), Number(b)) if a == b => (Prop, call("LE.le")),
                    ("<", Number(a), Number(b)) if a == b => (Prop, call("LT.lt")),
                    ("∧", Prop, Prop) => (Prop, call("And")),
                    ("∨", Prop, Prop) => (Prop, call("Or")),
                    ("↔", Prop, Prop) => (Prop, call("Iff")),
                    ("→", Prop, Prop) => (Prop, format!("({x} → {y})")),
                    _ => continue,
                };
                results.push((*l, value));
            }
        }
        if matches!(results.as_slice(), [(_, (Prop, _)), _, ..]) {
            let mut scalars = self
                .bound
                .iter()
                .filter(|(_, ty)| matches!(ty, Number(_)))
                .map(|(_, ty)| *ty);
            if let Some(domain) = scalars.next().filter(|d| scalars.all(|other| other == *d)) {
                if results.iter().any(|(ty, _)| *ty == domain) {
                    results.retain(|(ty, _)| *ty == domain);
                }
            }
            if results.len() == 2 && results.iter().any(|(t, _)| *t == Number(Scalar::Rational)) {
                results.retain(|(ty, _)| *ty != Number(Scalar::Rational));
            }
            if results.len() != 1 {
                return Err(self.error(id, "ambiguous ℕ, ℤ, ℚ or ℝ comparison, annotate a numeral"));
            }
        }
        if results.is_empty() {
            return Err(self.error(id, "no matching typed operation"));
        }
        Ok(results.into_iter().map(|(_, v)| v).collect())
    }

    fn read(&mut self, id: usize) -> Checked<Readings> {
        use Scalar::*;
        use Type::*;
        let children = self.children(id);
        let one = |typ, code| Ok(vec![(typ, code)]);
        match (self.kind(id), children) {
            ("reference", _) => self.reference(id),
            ("NUM", _) => Ok([Natural, Integer, Rational, Real]
                .into_iter()
                .map(|d| (Number(d), format!("({} : {})", self.token(id), d.lean())))
                .collect()),
            ("atom", [_, value, _, dom, _]) => {
                let ty = Number(self.domain(*dom));
                one(ty, self.expected(*value, ty)?)
            }
            ("cast", [_, _, value, _, target, _]) => {
                let ty = self.domain(*target);
                let readings = self.read(*value)?;
                let (source, head) = match ty {
                    Rational => (Integer, "Int.cast"),
                    Real if readings.len() == 1 && readings[0].0 == Number(Rational) => {
                        (Rational, "Rat.cast")
                    }
                    Integer | Real => (Natural, "Nat.cast"),
                    Natural => return Err(self.error(id, "unexpected cast destination")),
                };
                let mut inputs = readings.into_iter().filter(|(t, _)| *t == Number(source));
                let (Some((_, arg)), None) = (inputs.next(), inputs.next()) else {
                    return Err(self.error(id, "expected a unique cast operand"));
                };
                one(Number(ty), format!("(_root_.{head} {arg} : {})", ty.lean()))
            }
            ("power", [sign, value])
                if self.children(*sign).is_empty() && self.token(*sign) == "-" =>
            {
                let readings = self
                    .read(*value)?
                    .into_iter()
                    .filter(|(ty, _)| matches!(ty, Number(Integer | Rational)))
                    .map(|(ty, arg)| (ty, format!("(_root_.Neg.neg {arg})")))
                    .collect::<Vec<_>>();
                if readings.is_empty() {
                    return Err(self.error(id, "expected an integer or rational operand"));
                }
                Ok(readings)
            }
            ("maximum", [_, a, b] | [_, _, a, _, b, _]) => {
                let x = self.expected(*a, Number(Real))?;
                let y = self.expected(*b, Number(Real))?;
                one(Number(Real), format!("(_root_.Max.max {x} {y})"))
            }
            ("absolute", [_, value, _]) => {
                let arg = self.expected(*value, Number(Real))?;
                one(Number(Real), format!("(_root_.abs {arg})"))
            }
            ("atom" | "proposition", [_, value, _]) => self.read(*value),
            ("proposition", [v]) if self.token_is_false(*v) => one(Prop, "_root_.False".into()),
            ("proposition", [_, p]) if self.kind(*p) == "proposition" => {
                let arg = self.expected(*p, Prop)?;
                one(Prop, format!("(_root_.Not {arg})"))
            }
            ("proposition" | "expression", [function, arg]) => {
                let f = self.read(*function)?;
                let x = self.read(*arg)?;
                self.combine(id, "apply", f, x)
            }
            ("quantified", [q, binder, _, dom, _, body]) => {
                let d = self.domain(*dom);
                let name = self.bind(*binder, Number(d))?;
                let value = self.expected(*body, Prop)?;
                self.bound.pop();
                let parameter = format!("(«{name}» : {})", d.lean());
                one(
                    Prop,
                    if self.token(*q) == "∀" {
                        format!("(∀ {parameter}, {value})")
                    } else {
                        format!("(_root_.Exists (fun {parameter} => {value}))")
                    },
                )
            }
            ("comparison", [a, rel, b]) => {
                let left = self.read(*a)?;
                let right = self.read(*b)?;
                self.combine(*rel, self.token(*rel), left, right)
            }
            ("power", [base, _]) => {
                let squares: Readings = self
                    .read(*base)?
                    .into_iter()
                    .filter(|(t, _)| matches!(t, Number(_)))
                    .map(|(t, x)| (t, format!("(_root_.HPow.hPow {x} (2 : ℕ))")))
                    .collect();
                if squares.is_empty() {
                    return Err(self.error(id, "square requires a scalar"));
                }
                Ok(squares)
            }
            ("composition", [_, first, rest @ .., _]) => {
                let mut names = std::iter::once(*first)
                    .chain(rest.iter().map(|p| self.children(*p)[1]))
                    .rev();
                let mut value = self.reference(names.next().unwrap())?;
                for outer in names {
                    value = self.combine(id, "∘", self.reference(outer)?, value)?;
                }
                Ok(value)
            }
            (_, [single]) => self.read(*single),
            (
                "term" | "intersection" | "sum" | "product" | "formula" | "implication"
                | "disjunction" | "conjunction",
                [first, rest @ ..],
            ) => {
                let mut value = self.read(*first)?;
                for part in rest {
                    let piece = self.children(*part);
                    let right = self.read(piece[1])?;
                    value = self.combine(*part, self.token(piece[0]), value, right)?;
                }
                Ok(value)
            }
            _ => Err(self.error(id, "unsupported mathematical syntax")),
        }
    }

    fn token_is_false(&self, id: usize) -> bool {
        self.children(id).is_empty() && self.token(id) == "⊥"
    }

    fn definition(&mut self, id: usize) -> Checked<(String, Type, String)> {
        use Type::*;
        let def = self.children(id);
        let name = self.fresh(def[1])?;
        let (typ, assignment) = match self.children(def[2]) {
            [_, dom, _, value] => {
                let ty = Number(self.domain(*dom));
                let body = self.expected(*value, ty)?;
                (ty, format!(": {} := {body}", ty.lean()))
            }
            [_, _, dom, _, _, binder, _, formula, _] => {
                let d = self.domain(*dom);
                let x = self.bind(*binder, Number(d))?;
                let predicate = self.expected(*formula, Prop)?;
                let literal = format!("_root_.setOf (fun («{x}» : {}) => {predicate})", d.lean());
                (Set(d), format!(": {} := {literal}", Set(d).lean()))
            }
            [parameter, value] => {
                let p = self.children(*parameter);
                let d = self.domain(p[3]);
                let x = self.bind(p[1], Number(d))?;
                let (result, expr) = match self.children(*value) {
                    [_, e] => (Some(d), *e),
                    [_, t, _, e] => ((self.kind(*t) == "domain").then(|| self.domain(*t)), *e),
                    _ => return Err(self.error(*value, "unsupported function result")),
                };
                let out = result.map_or(Prop, Number);
                let body = self.expected(expr, out)?;
                (
                    Function(d, result),
                    format!("(«{x}» : {}) : {} := {body}", d.lean(), out.lean()),
                )
            }
            _ => return Err(self.error(id, "unsupported definition")),
        };
        Ok((
            name.to_owned(),
            typ,
            format!("noncomputable def «{name}» {assignment}"),
        ))
    }

    fn claim(&mut self, id: usize) -> Checked<(String, Type, String)> {
        let statement = self.children(self.children(id)[1]);
        let label = statement[0];
        let name = if self.kind(label) == "qualified" {
            let parts = self.children(label);
            let mut n = self.token(parts[0]).to_owned();
            for component in &parts[1..] {
                n.push('.');
                n.push_str(self.token(self.children(*component)[1]));
            }
            if self.declared.contains_key(&n) {
                return Err(self.error(label, "duplicate declaration"));
            }
            n
        } else {
            self.fresh(label)?.to_owned()
        };
        let lean_name = name
            .split('.')
            .map(|s| format!("«{s}»"))
            .collect::<Vec<_>>()
            .join(".");
        let mut binders = String::new();
        for item in &statement[2..statement.len() - 3] {
            let c = self.children(*item);
            match self.kind(*item) {
                "binding" => {
                    let ty = self.annotation(c[c.len() - 2]);
                    for &slot in &c[1..c.len() - 2] {
                        let token = if self.kind(slot) == "moreName" {
                            self.children(slot)[1]
                        } else {
                            slot
                        };
                        let x = self.bind(token, ty)?;
                        if self.token(c[0]) == "implicit" {
                            binders.push_str(&format!(" {{«{x}» : {}}}", ty.lean()));
                        } else {
                            binders.push_str(&format!(" («{x}» : {})", ty.lean()));
                        }
                    }
                }
                "premise" => {
                    let prop = self.expected(c[3], Type::Prop)?;
                    let x = self.bind(c[1], Type::Evidence)?;
                    binders.push_str(&format!(" («{x}» : {prop})"));
                }
                _ => return Err(self.error(*item, "unsupported statement item")),
            }
        }
        let mut goal = self.expected(statement[statement.len() - 2], Type::Prop)?;
        if !binders.is_empty() {
            goal = format!("∀{binders}, {goal}");
        }
        Ok((
            name,
            Type::Evidence,
            // @ suppresses Lean's automatic lambda insertion for implicit binders.
            format!("theorem {lean_name} : ({goal}) → ({goal}) := fun h => @h"),
        ))
    }

    fn declaration(&mut self, id: usize) -> Checked<Target> {
        let (visibility, item) = match self.children(id) {
            [item] => ("public", *item),
            [v, item] => (self.token(*v), *item),
            _ => return Err(self.error(id, "unsupported declaration")),
        };
        let kind = match self.kind(item) {
            "definition" => "def",
            "claim" => "theorem",
            _ => {
                return Err(self.error(
                    item,
                    "axioms and conjectures require separate authorization",
                ))
            }
        };
        let (name, ty, code) = if kind == "def" {
            self.definition(item)?
        } else {
            self.claim(item)?
        };
        // The definition cannot reference itself. Its parameters leave
        // scope before the new name becomes available to the next item.
        self.bound.clear();
        self.declared.insert(name.clone(), ty);
        Ok(Target {
            name,
            kind: kind.into(),
            visibility: visibility.into(),
            span: self.syntax[id].span,
            code,
        })
    }
}

pub(crate) fn interpret(source: &str) -> Checked<Vec<Target>> {
    let tree = parser::parse(source, "document")?;
    if !tree.complete {
        let pos = tree.diagnostics.first().map_or(0, |d| d.span[0]);
        return Err(Error::new(pos, "baseline: incomplete syntax"));
    }
    let mut depths = Vec::with_capacity(tree.syntax.len());
    for row in &tree.syntax {
        let depth = 1 + row
            .children
            .iter()
            .map(|&i| depths[i])
            .max()
            .unwrap_or(0usize);
        if depth > 128 || row.children.len() > 4096 {
            return Err(Error::new(row.span[0], "baseline: syntax limit"));
        }
        depths.push(depth);
    }
    let mut baseline = Interpreter {
        source,
        syntax: &tree.syntax,
        declared: BTreeMap::new(),
        bound: vec![],
    };
    let mut result = vec![];
    for &top in baseline.children(tree.syntax.len() - 1) {
        if baseline.kind(top) != "item" {
            return Err(baseline.error(top, "module and dependency comparison unavailable"));
        }
        let item = baseline.children(top)[0];
        match baseline.kind(item) {
            "declaration" => result.push(baseline.declaration(item)?),
            "heading" | "link" => {}
            _ => return Err(baseline.error(item, "display comparison unavailable")),
        }
    }
    if result.is_empty() {
        return Err(Error::new(0, "baseline: missing mathematical declarations"));
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn claim(params: &str, goal: &str) -> String {
        format!("lemma question\n{params}show {goal}\nproof\nby ?hole\nend")
    }

    #[test]
    fn claim_retains_order_and_location_without_an_assumption() {
        let body = claim(
            "let n, m : ℕ\nassume hm : n ≤ m\nassume hn : n = n\n",
            "∀ k : ℕ, m < k → n < k",
        );
        let source = format!("-- λ\r\nprivate {}\r\n", body.replace('\n', "\r\n"));
        let result = interpret(&source).unwrap();
        assert_eq!(result.len(), 1);
        let target = &result[0];
        assert_eq!(target.name, "question");
        assert_eq!(target.kind, "theorem");
        assert_eq!(target.visibility, "private");
        assert_eq!(target.span, ["-- λ\r\n".len(), source.len()]);
        assert_eq!(target.code,
            "theorem «question» : (∀ («n» : ℕ) («m» : ℕ) («hm» : (_root_.LE.le «n» «m»)) («hn» : (_root_.Eq «n» «n»)), (∀ («k» : ℕ), ((_root_.LT.lt «m» «k») → (_root_.LT.lt «n» «k»)))) → (∀ («n» : ℕ) («m» : ℕ) («hm» : (_root_.LE.le «n» «m»)) («hn» : (_root_.Eq «n» «n»)), (∀ («k» : ℕ), ((_root_.LT.lt «m» «k») → (_root_.LT.lt «n» «k»)))) := fun h => @h");
        let changed = source.replace("by ?hole", "by Lean Eq.symm hn");
        assert_eq!(target.code, interpret(&changed).unwrap()[0].code);
        assert_ne!(
            target.code,
            interpret(&source.replace("n < k", "n ≤ k")).unwrap()[0].code
        );
    }

    #[test]
    fn definitions_are_ordered_and_cast_the_entire_operand() {
        let source = "define oneN : ℕ = 1\n\
                      define emb(x : ℕ) : ℝ = (↑(x + oneN) : ℝ)\n\
                      define bump(x : ℝ) = x + 1\n\
                      define ok(x : ℝ) : Prop = 0 < x\n\
                      define A : Set ℝ = {x | ok x}\n\
                      lemma map\nlet n : ℕ\nshow (bump ∘ emb)(n) ∈ A\nproof\nby ?goal\nend";
        let rows = interpret(source).unwrap();
        assert_eq!(rows.len(), 6);
        assert_eq!(rows[1].kind, "def");
        assert_eq!(rows[1].visibility, "public");
        assert_eq!(rows[1].code,
            "noncomputable def «emb» («x» : ℕ) : ℝ := (_root_.Nat.cast (_root_.HAdd.hAdd «x» _root_.«oneN») : ℝ)");
        assert!(rows[4]
            .code
            .contains("_root_.setOf (fun («x» : ℝ) => (_root_.«ok» «x»))"));
        assert!(rows[5].code.contains("_root_.Membership.mem _root_.«A» ((_root_.Function.comp _root_.«bump» _root_.«emb») «n»)"));
        assert!(interpret(&source.replace("bump ∘ emb", "emb ∘ bump")).is_err());
        assert!(interpret(&source.replace("↑(x + oneN)", "(x + oneN)")).is_err());
    }

    #[test]
    fn arithmetic_requires_one_reading_and_never_coerces_implicitly() {
        let mixed = "let n : ℕ\nlet x : ℝ\n";
        for goal in ["0 < 1", "x + n = x", "(n : ℝ) = x", "(↑x : ℝ) = x", "n ≤ x"] {
            assert!(interpret(&claim(mixed, goal)).is_err(), "{goal}");
        }
        assert!(interpret(&claim("", "0 = 0")).is_err());
        let typed = interpret(&claim(mixed, "(0 : ℝ) < 1")).unwrap();
        assert!(typed[0].code.contains("(_root_.LT.lt (0 : ℝ) (1 : ℝ))"));
        let natural = interpret(&claim("let m,n ∈ ℕ\n", "0 + 2 × 3 ^ 2 <= 10")).unwrap();
        assert!(natural[0].code.contains("(_root_.HAdd.hAdd (0 : ℕ) (_root_.HMul.hMul (2 : ℕ) (_root_.HPow.hPow (3 : ℕ) (2 : ℕ))))"));
    }

    #[test]
    fn proposition_and_set_roles_remain_distinct() {
        let params = "let P : ℕ → Prop\nlet Q : Prop\nlet S, T : Set ℕ\nlet f : ℕ → ℕ\n";
        let logic = "¬Q ∧ (S ⊆ T ∪ S ∩ T) ↔ ∃ n : ℕ, P n ∨ (f = f → ⊥)";
        let result = interpret(&claim(params, logic)).unwrap();
        for head in [
            "Not",
            "And",
            "HasSubset.Subset",
            "Union.union",
            "Inter.inter",
            "Iff",
            "Exists",
            "Or",
            "Eq",
            "False",
        ] {
            assert!(result[0].code.contains(&format!("_root_.{head}")));
        }
        for goal in ["P = P", "S = P", "0 ∈ P", "S 0", "f 0", "Q = Q", "S ∈ T"] {
            assert!(interpret(&claim(params, goal)).is_err(), "{goal}");
        }
    }

    #[test]
    fn unknown_or_capturing_names_and_unsupported_items_fail_closed() {
        for source in [
            "define f(n : ℕ) = f(n)",
            "define a : ℕ = b\ndefine b : ℕ = 0",
            "define a : ℕ = 1\ndefine a : ℕ = 2",
            "define f : ℕ = Nat.zero",
            "module M\ndefine x : ℕ = 1",
            "import U\ndefine x : ℕ = 1",
            "axiom bad\nshow ⊥\nend",
            "conjecture bad\nshow ⊥\nend",
            "title \"def bad : Prop := False\"",
            "equation bad : ⊥",
            "theorem incomplete",
        ] {
            assert!(interpret(source).is_err(), "{source}");
        }
        for params in ["let n : ℕ\n", "let n, n : ℕ\n", "let add_comm : ℝ\n"] {
            assert!(interpret(&claim(params, "∀ n : ℕ, n = n")).is_err());
        }
        let scoped = claim("assume h : ∀ n : ℕ, n = n\n", "h");
        assert!(interpret(&scoped).is_err());
        let names = claim("", "(∀ n : ℕ, n = n) ∧ (∀ n : ℝ, n = n)");
        assert!(interpret(&names).is_ok());
    }
}
