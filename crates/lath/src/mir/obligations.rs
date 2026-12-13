//! Typed source obligations, before search, kernel checking or authorization.
//! Facts record the available propositions, never proof or verification status.

use super::logic::Logic;
use serde_json::{json, Map, Value};
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

type Check<T> = Result<T, &'static str>;
type Terms<'a> = HashMap<&'a str, Rc<Value>>;
const LIMIT: &str = "scope.limit";
const SHAPE: &str = "proof.structure";

#[derive(Clone, Default)]
struct Context<'a> {
    facts: Terms<'a>,
    choices: Terms<'a>,
    arbitrary: HashSet<&'a str>,
}

struct Collector<'a> {
    logic: Logic<'a>,
    holes: HashSet<&'a str>,
    work: Cell<usize>,
    unavailable: usize,
    origin: &'a str,
    diagnostics: Vec<Value>,
    obligations: Vec<Value>,
}

fn text(value: &Value) -> Check<&str> {
    value.as_str().ok_or(SHAPE)
}

fn prop(op: &str, a: Value, b: Value) -> Value {
    Value::Array(vec![op.into(), "Prop".into(), a, b])
}

fn mentions(term: &Value, id: &str) -> bool {
    term[0] == "reference" && term[2] == id
        || term
            .as_array()
            .is_some_and(|args| args.iter().skip(2).any(|a| mentions(a, id)))
}

impl<'a> Collector<'a> {
    fn node(&self, id: &str) -> Check<&'a Value> {
        self.logic.nodes.get(id).copied().ok_or(SHAPE)
    }

    fn targets(&self, id: &str, role: &str) -> &[&'a str] {
        self.logic.targets(id, role)
    }

    fn one(&self, id: &str, role: &str) -> Check<&'a str> {
        match self.targets(id, role) {
            [target] => Ok(*target),
            _ => Err(SHAPE),
        }
    }

    fn charge(&self, n: usize) -> Check<()> {
        self.work.set(self.work.get().checked_sub(n).ok_or(LIMIT)?);
        Ok(())
    }

    // A fresh MIR binder has a distinct ID even when a sibling uses the same
    // spelling. Only earlier, in-scope choices can occur in a witness. Copy
    // each replacement once per occurrence without reapplying the mapping.
    fn rewrite(&self, term: &Value, choices: &Terms, depth: usize) -> Check<Value> {
        if depth > 96 {
            return Err(LIMIT);
        }
        self.charge(1)?;
        if term.is_string() {
            return Ok(term.clone());
        }
        if term[0] == "reference" {
            if let Some(replacement) = choices.get(text(&term[2])?) {
                if term[1] != replacement[1] {
                    return Err("type.witness");
                }
                return self.rewrite(replacement, &Terms::new(), depth);
            }
        }
        let args = term.as_array().ok_or(SHAPE)?;
        if matches!(term[0].as_str(), Some("∀" | "∃")) && choices.contains_key(text(&term[2])?)
        {
            // A bound occurrence cannot be replaced, including a malformed
            // graph reusing the identity of an active witness.
            return Err("scope.capture");
        }
        args.iter()
            .map(|arg| self.rewrite(arg, choices, depth + 1))
            .collect::<Check<Vec<_>>>()
            .map(Value::Array)
    }

    fn expression(&self, key: &str, ctx: &Context) -> Check<Value> {
        self.rewrite(&self.logic.expression(key)?, &ctx.choices, 0)
    }

    fn instance(&self, family: &Value, key: &str, value: Value) -> Check<Value> {
        self.rewrite(family, &Terms::from([(key, Rc::new(value))]), 0)
    }

    fn variable(&self, id: &str) -> Check<Value> {
        let node = self.node(id)?;
        if node["status"] != "resolved" {
            return Err("scope.unknown_binder");
        }
        Ok(json!(["reference", text(&node["type"])?, id]))
    }

    fn premise<'b>(&self, step: &str, ctx: &'b Context) -> Check<&'b Value> {
        let key = self.one(self.one(step, "uses")?, "refers")?;
        if let Some(fact) = ctx.facts.get(key) {
            return Ok(fact);
        }
        let node = self.node(key)?;
        if node["role"] == "fact"
            || (matches!(node["form"].as_str(), Some("theorem" | "lemma"))
                && self.targets(key, "binds").is_empty())
        {
            return Err("proof.incomplete_dependency");
        }
        Err("proof.missing_premise")
    }

    fn issue(&mut self, code: &str) {
        self.diagnostics
            .push(json!({"code":code,"origin":self.origin}));
    }

    fn emit(
        &mut self,
        step: &str,
        ctx: &Context,
        goal: Value,
        implicit: Option<&str>,
    ) -> Check<()> {
        if goal[1] != "Prop" {
            return Err("type.mismatch");
        }
        let mut arguments = Vec::new();
        let (reason, name) = if let Some(name) = implicit {
            (None, name)
        } else {
            let id = self.one(step, "reason")?;
            let row = self.node(id)?;
            self.origin = text(&row["origin"])?;
            let name = text(&row["value"])?;
            if row["form"] == "unfinished" {
                if name.starts_with('?') && !self.holes.insert(name) {
                    self.issue("proof.duplicate_hole");
                }
                self.issue("proof.hole");
            }
            // A derived fact cannot enter scope if a required local fact or
            // closed claim was withheld. The logic and dependency passes
            // report the precise cause at the use site. This counter also
            // covers a missing premise inside a nested justification.
            let blocked = self.targets(id, "uses").iter().any(|usage| {
                self.targets(usage, "refers").iter().any(|key| {
                    !ctx.facts.contains_key(key)
                        && self.node(key).is_ok_and(|n| {
                            n["role"] == "fact"
                                || (matches!(
                                    n["form"].as_str(),
                                    Some("lemma" | "theorem" | "axiom" | "conjecture")
                                ) && self.targets(key, "binds").is_empty())
                        })
                })
            });
            self.unavailable += usize::from(blocked);
            for key in self.targets(id, "expression") {
                arguments.push(self.expression(key, ctx)?);
            }
            (Some(id), name)
        };
        let context = self.targets(step, "context");
        self.charge(context.len())?;
        let mut premises = Map::new();
        for (id, fact) in &ctx.facts {
            premises.insert((*id).to_owned(), self.rewrite(fact, &Terms::new(), 0)?);
        }
        let mut item = json!({"step":step, "reason":reason, "name":name, "context":context});
        item["goal"] = goal;
        item["arguments"] = Value::Array(arguments);
        item["premises"] = Value::Object(premises);
        self.obligations.push(item);
        Ok(())
    }

    fn chain(&mut self, owner: &str, goal: &Value, ctx: &Context) -> Check<()> {
        let mut start = None;
        let mut previous = None;
        let mut op = "=";
        for step in self.targets(owner, "step").to_vec() {
            let row = self.node(step)?;
            self.origin = text(&row["origin"])?;
            let left = self.expression(self.one(step, "left")?, ctx)?;
            let right = self.expression(self.one(step, "right")?, ctx)?;
            let link = text(&row["op"])?;
            if self.targets(step, "structure").len() != 1 || !matches!(link, "<" | "≤" | "=") {
                return Err("type.comparison");
            }
            if let Some(ref prior) = previous {
                if !self.logic.same(prior, &left)? {
                    return Err("proof.chain_gap");
                }
            } else {
                start = Some(left.clone());
            }
            if link == "<" || op == "=" {
                op = link;
            }
            self.emit(step, ctx, prop(link, left, right.clone()), None)?;
            previous = Some(right);
        }
        self.origin = text(&self.node(owner)?["origin"])?;
        if !self
            .logic
            .same(&prop(op, start.ok_or(SHAPE)?, previous.ok_or(SHAPE)?), goal)?
        {
            return Err("proof.chain_goal");
        }
        Ok(())
    }

    fn strict_cases(&self) -> Check<bool> {
        // Use the actual branch labels. A weak inequality cannot be split
        // with disjunction syntax, even if both generated proofs would close.
        let finish = self.node(self.origin)?;
        let cases = self.node(text(&finish["children"][0])?)?;
        let labels = self.node(text(
            cases["children"]
                .as_array()
                .and_then(|v| v.last())
                .ok_or(SHAPE)?,
        )?)?;
        Ok(self.node(text(&labels["children"][0])?)?["kind"] == "strict")
    }

    fn branches(&mut self, step: &str, goal: Value, ctx: Context<'a>, depth: usize) -> Check<()> {
        let [first, second] = self.targets(step, "branch") else {
            return Err(SHAPE);
        };
        let (first, second) = (*first, *second);
        let (mut left, mut right) = (ctx.clone(), ctx);
        let (a, b) = match text(&self.node(step)?["form"])? {
            "parts" => {
                let pair = self.logic.reduce(&goal)?;
                if pair[0] != "∧" {
                    return Err("proof.parts");
                }
                (pair[2].clone(), pair[3].clone())
            }
            "directions" => {
                let iff = self.logic.reduce(&goal)?;
                if iff[0] != "↔" {
                    return Err("proof.directions");
                }
                (
                    prop("→", iff[2].clone(), iff[3].clone()),
                    prop("→", iff[3].clone(), iff[2].clone()),
                )
            }
            "cases" => {
                let premise = self.premise(step, &left)?;
                let strict = self.strict_cases()?;
                let (p, q) = if !strict && premise[0] == "∈" && premise[3][0] == "∪" {
                    (
                        prop("∈", premise[2].clone(), premise[3][2].clone()),
                        prop("∈", premise[2].clone(), premise[3][3].clone()),
                    )
                } else {
                    let fact = if premise[0] == "∨" {
                        premise.clone()
                    } else {
                        self.logic.reduce(premise)?
                    };
                    match (strict, fact[0].as_str()) {
                        (true, Some("≤")) => (
                            prop("<", fact[2].clone(), fact[3].clone()),
                            prop("=", fact[2].clone(), fact[3].clone()),
                        ),
                        (false, Some("∨")) => (fact[2].clone(), fact[3].clone()),
                        _ => return Err("proof.cases"),
                    }
                };
                left.facts.insert(self.one(first, "binds")?, Rc::new(p));
                right.facts.insert(self.one(second, "binds")?, Rc::new(q));
                (goal.clone(), goal)
            }
            "induction" => {
                let key = self.one(self.one(step, "uses")?, "refers")?;
                if self.node(key)?["type"] != "ℕ" || !left.arbitrary.remove(key) {
                    return Err("proof.induction");
                }
                right.arbitrary.remove(key);
                if left
                    .facts
                    .values()
                    .chain(left.choices.values())
                    .any(|t| mentions(t, key))
                {
                    return Err("proof.dependent_induction");
                }
                let [pred, prior] = self.targets(second, "binds") else {
                    return Err(SHAPE);
                };
                let k = self.variable(pred)?;
                if k[1] != "ℕ" {
                    return Err("proof.induction");
                }
                right
                    .facts
                    .insert(*prior, Rc::new(self.instance(&goal, key, k.clone())?));
                let zero = json!(["number", "ℕ", "0"]);
                let next = json!(["+", "ℕ", k, ["number", "ℕ", "1"]]);
                (
                    self.instance(&goal, key, zero)?,
                    self.instance(&goal, key, next)?,
                )
            }
            _ => return Err(SHAPE),
        };
        self.proof(first, a, left, depth + 1)?;
        self.proof(second, b, right, depth + 1)
    }

    fn proof(
        &mut self,
        owner: &str,
        mut goal: Value,
        mut ctx: Context<'a>,
        depth: usize,
    ) -> Check<()> {
        if depth >= 48 {
            return Err(LIMIT);
        }
        let steps = self.targets(owner, "step").to_vec();
        for (position, &step) in steps.iter().enumerate() {
            self.charge(1)?;
            let row = self.node(step)?;
            self.origin = text(&row["origin"])?;
            let form = text(&row["form"])?;
            let finish = matches!(
                form,
                "chain"
                    | "parts"
                    | "directions"
                    | "cases"
                    | "induction"
                    | "by"
                    | "conclusion"
                    | "since"
            );
            if finish != (position + 1 == steps.len()) {
                return Err("proof.incomplete");
            }
            match form {
                "take" if goal[0] == "⊆" => {
                    let x = self.variable(self.one(step, "binds")?)?;
                    goal = prop(
                        "→",
                        prop("∈", x.clone(), goal[2].clone()),
                        prop("∈", x, goal[3].clone()),
                    );
                }
                "take" | "choose" => {
                    if row["status"] == "invalid" {
                        return Err("scope.capture");
                    }
                    let quantifier = if form == "take" { "∀" } else { "∃" };
                    if row["status"] != "unchecked" || goal[0] != quantifier {
                        return Err("proof.quantifier");
                    }
                    let id = self.one(step, "instantiates")?;
                    if goal[2] != id || goal[3] != self.node(id)?["type"] {
                        return Err("proof.quantifier");
                    }
                    if form == "choose" {
                        let witness = self.expression(self.one(step, "witness")?, &ctx)?;
                        if witness[1] != goal[3] {
                            return Err("type.witness");
                        }
                        ctx.choices.insert(id, Rc::new(witness));
                        goal = self.rewrite(&goal[4], &ctx.choices, 0)?;
                    } else {
                        ctx.arbitrary.insert(id);
                        goal = goal[4].clone();
                    }
                }
                "obtain" => {
                    let fact = self.premise(step, &ctx)?;
                    if fact[0] != "∃" {
                        return Err("proof.obtain");
                    }
                    let [witness, evidence] = self.targets(step, "binds") else {
                        return Err(SHAPE);
                    };
                    let x = self.variable(witness)?;
                    if x[1] != fact[3] {
                        return Err("type.witness");
                    }
                    let property = self.instance(&fact[4], text(&fact[2])?, x)?;
                    ctx.facts.insert(*evidence, Rc::new(property));
                }
                "assume" | "have" => {
                    let id = self.one(step, "binds")?;
                    let statement = self.expression(self.one(id, "proposition")?, &ctx)?;
                    let before = (self.diagnostics.len(), self.unavailable);
                    if form == "assume" {
                        if !matches!(goal[0].as_str(), Some("→" | "¬")) {
                            goal = self.logic.reduce(&goal)?;
                        }
                        if !matches!(goal[0].as_str(), Some("→" | "¬"))
                            || !self.logic.same(&goal[2], &statement)?
                        {
                            return Err("proof.assumption");
                        }
                        goal = if goal[0] == "¬" {
                            json!(["⊥", "Prop"])
                        } else {
                            goal[3].clone()
                        };
                    } else if self.targets(step, "step").is_empty() {
                        self.emit(step, &ctx, statement.clone(), None)?;
                    } else {
                        self.proof(step, statement.clone(), ctx.clone(), depth + 1)?;
                    }
                    if before == (self.diagnostics.len(), self.unavailable) {
                        ctx.facts.insert(id, Rc::new(statement));
                    }
                }
                "contradiction" => {
                    ctx.facts.insert(
                        self.one(step, "binds")?,
                        Rc::new(json!(["¬", "Prop", goal])),
                    );
                    goal = json!(["⊥", "Prop"]);
                }
                "prove" => {
                    if goal[0] != "∨" {
                        goal = self.logic.reduce(&goal)?
                    }
                    if goal[0] != "∨" {
                        return Err("proof.disjunction");
                    }
                    goal = match text(&row["side"])? {
                        "left" => goal[2].clone(),
                        "right" => goal[3].clone(),
                        _ => return Err(SHAPE),
                    };
                }
                "chain" => return self.chain(step, &goal, &ctx),
                "parts" | "directions" | "cases" | "induction" => {
                    return self.branches(step, goal, ctx, depth)
                }
                "by" => return self.emit(step, &ctx, goal, None),
                "conclusion" | "since" => {
                    let written = match self.targets(step, "expression") {
                        [end] if form == "conclusion" => self.expression(end, &ctx)?,
                        [first, middle, end] if form == "since" => {
                            let premise = self.expression(first, &ctx)?;
                            let result = self.expression(middle, &ctx)?;
                            if !self.logic.same(&self.expression(end, &ctx)?, &result)? {
                                return Err("proof.since");
                            }
                            self.emit(step, &ctx, premise, Some("premise"))?;
                            result
                        }
                        _ => return Err(SHAPE),
                    };
                    if !self.logic.same(&written, &goal)? {
                        return Err("proof.conclusion");
                    }
                    return self.emit(step, &ctx, goal, Some(form));
                }
                _ => return Err(SHAPE),
            }
        }
        Err("proof.incomplete")
    }

    fn declaration(&mut self, decl: &'a Value, closed: &mut Context<'a>) -> Check<()> {
        let id = text(&decl["id"])?;
        self.origin = text(&decl["origin"])?;
        self.holes.clear();
        let goal = self.logic.expression(self.one(id, "conclusion")?)?;
        let bindings = self.targets(id, "binds");
        let is_closed = bindings.is_empty();
        // An approved assertion can supply its exact proposition without
        // supplying a proof. Never erase parameters or local hypotheses.
        if decl["form"] == "axiom" {
            if is_closed {
                closed.facts.insert(id, Rc::new(goal));
            }
            return Ok(());
        }
        let mut ctx = closed.clone();
        for key in bindings {
            if self.node(key)?["role"] == "premise" {
                let term = self.logic.expression(self.one(key, "proposition")?)?;
                ctx.facts.insert(*key, Rc::new(term));
            }
        }
        let before = (self.diagnostics.len(), self.unavailable);
        self.proof(id, goal.clone(), ctx, 0)?;
        if is_closed && before == (self.diagnostics.len(), self.unavailable) {
            closed.facts.insert(id, Rc::new(goal));
        }
        Ok(())
    }
}

pub(super) fn collect(
    mir: &Value,
    diagnostics: &mut Vec<Value>,
    approved: &HashSet<&str>,
) -> Vec<Value> {
    let mut pass = Collector {
        logic: Logic::new(mir),
        holes: HashSet::new(),
        // Charge scalar and array copies as well as actions. This also bounds
        // expansion when a succession of witnesses doubles its predecessor.
        work: Cell::new(2_000_000),
        unavailable: 0,
        origin: "syntax",
        diagnostics: Vec::new(),
        obligations: Vec::new(),
    };
    let mut closed = Context::default();
    for row in mir["nodes"].as_array().into_iter().flatten() {
        if row["kind"] == "declaration"
            && (matches!(row["form"].as_str(), Some("lemma" | "theorem"))
                || row["id"].as_str().is_some_and(|id| approved.contains(id)))
        {
            if pass.work.get() == 0 {
                pass.origin = row["origin"].as_str().unwrap_or("syntax");
                pass.issue(LIMIT);
            } else if let Err(code) = pass.declaration(row, &mut closed) {
                pass.issue(code);
            }
        }
    }
    diagnostics.extend(pass.diagnostics);
    pass.obligations
}

/// Scope and dependency checks run after the structural walk. Never advertise
/// a blocked signature as a premise, even several declarations downstream.
pub(super) fn exclude_unavailable(obligations: &mut [Value], declarations: &[Value]) {
    let blocked: HashSet<_> = declarations
        .iter()
        .filter(|d| d["state"] != "pending")
        .filter_map(|d| d["id"].as_str())
        .collect();
    for item in obligations {
        if let Some(facts) = item.get_mut("premises").and_then(Value::as_object_mut) {
            facts.retain(|key, _| !blocked.contains(key.as_str()));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::resolve;

    #[test]
    fn missing_or_cyclic_target_cannot_generate_an_obligation() {
        let source = "lemma same\nshow ∀ x : ℕ, x = x\nproof\ntake x\nby reflexivity\nend";
        let mut graph = resolve(source, "Main").unwrap()["mir"].clone();
        let root = graph["edges"]
            .as_array()
            .unwrap()
            .iter()
            .find(|e| e["role"] == "conclusion")
            .unwrap()["to"]
            .clone();
        for target in [json!("unknown"), root.clone()] {
            graph["nodes"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|n| n["id"] == root)
                .unwrap()["args"][0] = target.clone();
            let mut issues = Vec::new();
            assert!(collect(&graph, &mut issues, &HashSet::new()).is_empty());
            assert_eq!(issues.len(), 1);
            assert_eq!(
                issues[0]["code"],
                if target == root {
                    LIMIT
                } else {
                    "scope.unbound"
                }
            );
        }
    }

    #[test]
    fn deep_arithmetic_exhausts_reduction_without_recursing_unboundedly() {
        let mut expr = String::from("x");
        for _ in 0..120 {
            expr.push_str(" + x");
        }
        let source = format!("lemma deep\nlet x : ℕ\nshow {expr} = x\nproof\nby reflexivity\nend");
        let report = resolve(&source, "Main").unwrap();
        assert_eq!(report["diagnostics"][0]["code"], LIMIT);
        assert_eq!(report["declarations"][0]["state"], "incomplete");
        assert_eq!(report["obligations"], json!([]));
    }

    #[test]
    fn local_holes_and_transitive_dependencies_do_not_supply_premises() {
        let source = "lemma first\nshow ∀ x : ℕ, x = x\nproof\ntake x\nby ?gap\nend\n\
                      lemma second\nshow ∀ x : ℕ, x = x\nproof\nby first\nend\n\
                      lemma third\nshow ∀ x : ℕ, x = x\nproof\ntake x\n\
                      have h : x = x by ?local\nhave k : x = x by h\nby k\nend";
        let report = resolve(source, "Main").unwrap();
        let steps = report["obligations"].as_array().unwrap();
        assert_eq!(steps.len(), 5);
        assert!(steps.iter().all(|o| o["premises"] == json!({})));
        assert_eq!(report["declarations"][1]["state"], "incomplete");
        assert_eq!(report["declarations"][2]["state"], "incomplete");
    }
}
