//! Lower proof blocks from the shared concrete syntax. Record written goals,
//! lexical uses and open evidence without certifying any step.

use super::{expression, Graph, Scope};
use serde_json::{json, Value};

// Each direction of an equivalence creates an implication with no written
// expression of its own. Keep its consequent for subsequent introductions,
// without inventing a source origin for the derived goal.
#[derive(Clone)]
enum Goal {
    Written(String),
    Direction(String),
    Derived(String),
    Unknown,
}

impl Goal {
    fn target(&self) -> Option<&str> {
        match self {
            Self::Written(id) | Self::Derived(id) => Some(id),
            Self::Direction(_) | Self::Unknown => None,
        }
    }

    fn descendant(&self, target: Option<String>) -> Self {
        match target {
            Some(id) if matches!(self, Self::Written(_)) => Self::Written(id),
            Some(id) => Self::Derived(id),
            None => Self::Unknown,
        }
    }
}

impl Graph<'_> {
    fn step(&mut self, node: usize, form: &str, owner: &str, scope: &Scope) -> String {
        let step = self.record(node, "step", json!({"form": form, "status": "unchecked"}));
        self.edge(owner, "step", &step);
        // The context is the ordered scope *before* this action.
        for (key, _) in scope.values() {
            if self.row(key)["kind"] == "binder" {
                self.edge(&step, "context", key);
            }
        }
        step
    }

    fn introduce(
        &mut self,
        node: usize,
        scope: &mut Scope,
        step: &str,
        target: &Value,
    ) -> Option<String> {
        let take = self.text(self.children(node)[0]) == "take";
        if take && target["op"] == "⊆" {
            let left = self.row(target["args"][0].as_str()?);
            if let Some(domain) = left["type"].as_str().and_then(|t| t.strip_prefix("Set ")) {
                let domain = domain.to_owned();
                self.bind(
                    step,
                    scope,
                    self.children(node)[1],
                    "element",
                    Some(&domain),
                    None,
                );
            }
            return None;
        }
        let mut binder = Value::Null;
        if target["op"] == if take { "∀" } else { "∃" } {
            if let Some(key) = target["binder"].as_str() {
                self.edge(step, "instantiates", key);
                binder = self.row(key).clone();
            }
        }
        let typ = binder["type"].as_str();
        let name = if take {
            Some(self.text(self.children(node)[1]))
        } else {
            // A chosen term can refer to earlier choices, never to itself.
            let term = self.one(node, "term").expect("choice has a witness");
            let witness = self.expr(term, scope, typ);
            self.edge(step, "witness", &witness);
            match self.one(node, "assignment") {
                Some(assignment) => Some(self.text(self.children(assignment)[0])),
                None => binder["name"].as_str(),
            }
        };
        if binder["status"] != "resolved" || name != binder["name"].as_str() {
            self.row_mut(step)["status"] = json!("unknown");
            return None;
        }
        let name = name?;
        // An intervening fact may have claimed a name that was fresh in
        // the original statement. Never overwrite its identity on collision.
        if scope.get(name).is_some() {
            self.row_mut(step)["status"] = json!("invalid");
            return None;
        }
        scope.insert(
            name.to_owned(),
            (binder["id"].as_str()?.to_owned(), typ.map(str::to_owned)),
        );
        target["args"][0].as_str().map(str::to_owned)
    }

    // A case alternative or an obtained property can itself be existential.
    // Use its original expression only to recover the next binder's domain.
    // The obligation checker substitutes the actual witnesses independently.
    fn fact_shape(&self, reference: usize, scope: &Scope) -> Option<&Value> {
        let (key, _) = scope.get(&self.words(reference))?;
        let prop = self.row(key)["proposition"]
            .as_str()
            .or_else(|| self.closed_claims.get(key).map(String::as_str))
            .or_else(|| self.fact_shapes.get(key).map(String::as_str))?;
        Some(self.row(prop))
    }

    fn obtain(&mut self, node: usize, scope: &mut Scope, step: &str) {
        let reference = self.one(node, "reference").expect("obtain names a premise");
        self.reference(step, reference, scope);
        let exists = self.fact_shape(reference, scope).filter(|p| p["op"] == "∃");
        let property = exists
            .and_then(|p| p["args"][0].as_str())
            .map(str::to_owned);
        let typ = exists
            .and_then(|prop| prop["binder"].as_str())
            .and_then(|binder| self.row(binder)["type"].as_str())
            .map(str::to_owned);
        self.bind(
            step,
            scope,
            self.children(node)[1],
            "witness",
            typ.as_deref(),
            None,
        );
        let evidence = self.bind(
            step,
            scope,
            self.children(node)[3],
            "property",
            Some("Proof"),
            None,
        );
        if let Some(prop) = property {
            self.fact_shapes.insert(evidence, prop);
        }
    }

    fn action(
        &mut self,
        node: usize,
        scope: &mut Scope,
        owner: &str,
        goal: Option<&str>,
    ) -> Option<String> {
        let first = self.children(node)[0];
        let kind = self.kind(first);
        let keyword = match kind {
            "premise" | "fact" | "witness" => self.children(first)[0],
            _ => first,
        };
        let form = self.text(keyword).to_owned();
        let step = self.step(node, &form, owner, scope);
        let target = goal.map(|key| self.row(key).clone()).unwrap_or_default();
        match form.as_str() {
            "take" | "choose" => return self.introduce(node, scope, &step, &target),
            "assume" | "have" => {
                let formula = self.one(first, "formula").expect("local proposition");
                let prop = self.expr(formula, scope, Some("Prop"));
                // Establish a fact in the old scope. Neither the fact itself
                // nor any names used only within its subproof can leak in.
                if let Some(justification) = self.one(first, "justification") {
                    if let Some(proof) = self.one(justification, "proof") {
                        self.proof(proof, &mut scope.clone(), &step, Some(&prop));
                    } else {
                        let reason = self.one(justification, "reason").expect("fact reason");
                        self.reason(reason, scope, &step);
                    }
                }
                self.bind(
                    &step,
                    scope,
                    self.children(first)[1],
                    kind,
                    Some("Proof"),
                    Some(&prop),
                );
                if kind == "premise" {
                    return if target["op"] == "→" {
                        target["args"][1].as_str().map(str::to_owned)
                    } else {
                        None
                    };
                }
            }
            "obtain" => self.obtain(first, scope, &step),
            "contradiction" => {
                self.bind(
                    &step,
                    scope,
                    self.children(node)[1],
                    "contradiction",
                    Some("Proof"),
                    None,
                );
                return None;
            }
            "prove" => {
                let side = self.words(self.children(node)[1]);
                self.row_mut(&step)["side"] = json!(side);
                return if target["op"] == "∨" {
                    target["args"][usize::from(side == "right")]
                        .as_str()
                        .map(str::to_owned)
                } else {
                    None
                };
            }
            _ => unreachable!("complete action from the manuscript grammar"),
        }
        goal.map(str::to_owned)
    }

    pub(super) fn reason(&mut self, node: usize, scope: &mut Scope, owner: &str) {
        let first = self.children(node)[0];
        let form = match self.kind(first) {
            "METHOD" => "method",
            "HOLE" => "unfinished",
            "application" | "logic" => self.kind(first),
            _ => match self.text(first) {
                "Lean" => "explicit",
                "automatic" | "auto" => "automatic",
                "sorry" | "admit" => "unfinished",
                _ => self.kind(first),
            },
        };
        let status = if form == "unfinished" {
            "open"
        } else {
            "unchecked"
        };
        let reason = self.record(
            node,
            "reason",
            json!({
                "form": form, "status": status, "value": self.words(node),
            }),
        );
        self.edge(owner, "reason", &reason);
        self.contents(node, scope, Some(&reason));
    }

    pub(super) fn chain(
        &mut self,
        node: usize,
        scope: &mut Scope,
        owner: &str,
        goal: Option<&str>,
    ) {
        let expected = goal
            .map(|key| self.row(key))
            .filter(|r| {
                r["status"] == "resolved" && matches!(r["op"].as_str(), Some("=" | "<" | "≤"))
            })
            .and_then(|r| r["args"][0].as_str())
            .and_then(|key| self.row(key)["type"].as_str())
            .map(str::to_owned);
        let mut left = self.expr(self.children(node)[2], scope, expected.as_deref());
        let links = self.children(node)[3..].to_vec();
        for part in links {
            let link = if self.kind(part) == "nextStep" {
                if let Some(explicit) = self.one(part, "term") {
                    left = self.expr(explicit, scope, expected.as_deref());
                }
                self.one(part, "linkStep").expect("continued comparison")
            } else {
                part
            };
            let step = self.step(link, "comparison", owner, scope);
            let mut op = self.words(self.children(link)[0]);
            if op == "<=" {
                op = "≤".to_owned();
            }
            self.row_mut(&step)["op"] = json!(op);
            let left_type = self.row(&left)["type"].as_str().map(str::to_owned);
            let right = self.expr(
                self.children(link)[1],
                scope,
                left_type.as_deref().or(expected.as_deref()),
            );
            if let (Some(a), Some(b)) = (left_type.as_deref(), self.row(&right)["type"].as_str()) {
                if let Some(result) = expression::signature(&op, &[a, b]) {
                    self.structure(&step, &[op, a.to_owned(), b.to_owned(), result]);
                }
            }
            self.edge(&step, "left", &left);
            self.edge(&step, "right", &right);
            self.reason(self.children(link)[3], scope, &step);
            left = right;
        }
    }

    fn branches(&mut self, node: usize, scope: &Scope, owner: &str, goal: &Goal) {
        let form = self.kind(node);
        let branches = match form {
            "cases" => {
                self.reference(owner, self.children(node)[1], scope);
                self.one(node, "branches").expect("case alternatives")
            }
            "induction" => {
                self.reference(owner, self.children(node)[1], scope);
                node
            }
            _ => node,
        };
        for (index, proof) in self.all(branches, "proof").into_iter().enumerate() {
            let mut local = scope.clone();
            let branch = self.record(proof, "branch", json!({"index": index}));
            self.edge(owner, "branch", &branch);
            let mut subgoal = Goal::Unknown;
            match form {
                "cases" => {
                    // In the order split each label is one production.
                    // Disjunction labels consist of two words.
                    let names = if self.one(branches, "strict").is_some() {
                        [1, 5]
                    } else {
                        [2, 7]
                    };
                    let evidence = self.bind(
                        &branch,
                        &mut local,
                        self.children(branches)[names[index]],
                        "case",
                        Some("Proof"),
                        None,
                    );
                    if let Some(prop) = self
                        .fact_shape(self.children(node)[1], scope)
                        .filter(|p| p["op"] == "∨")
                        .and_then(|p| p["args"][index].as_str())
                    {
                        self.fact_shapes.insert(evidence, prop.to_owned());
                    }
                    subgoal = goal.clone();
                }
                "induction" => {
                    local.remove(self.text(self.children(node)[1]));
                    if index == 1 {
                        self.bind(
                            &branch,
                            &mut local,
                            self.children(node)[8],
                            "predecessor",
                            Some("ℕ"),
                            None,
                        );
                        let hypothesis = self.bind(
                            &branch,
                            &mut local,
                            self.children(node)[9],
                            "induction",
                            Some("Proof"),
                            None,
                        );
                        if let Some(id) = goal.target() {
                            self.fact_shapes.insert(hypothesis, id.to_owned());
                        }
                    }
                    // Both branches inherit the source family's endpoint types.
                    subgoal = goal.clone();
                }
                "parts" => {
                    let part = goal
                        .target()
                        .map(|key| self.row(key))
                        .filter(|target| target["op"] == "∧")
                        .and_then(|target| target["args"][index].as_str())
                        .map(str::to_owned);
                    subgoal = goal.descendant(part);
                }
                "directions" => {
                    if let Some(id) = goal
                        .target()
                        .map(|key| self.row(key))
                        .filter(|target| target["op"] == "↔")
                        .and_then(|target| target["args"][1 - index].as_str())
                    {
                        subgoal = Goal::Direction(id.to_owned());
                    }
                }
                _ => {}
            }
            self.block(proof, &mut local, &branch, subgoal);
        }
    }

    pub(super) fn proof(
        &mut self,
        node: usize,
        scope: &mut Scope,
        owner: &str,
        goal: Option<&str>,
    ) {
        let current = goal.map_or(Goal::Unknown, |id| Goal::Written(id.to_owned()));
        self.block(node, scope, owner, current);
    }

    fn block(&mut self, node: usize, scope: &mut Scope, owner: &str, mut current: Goal) {
        for action in self.all(node, "action") {
            let next = self.action(action, scope, owner, current.target());
            current = match (current, self.kind(self.children(action)[0])) {
                (Goal::Direction(id), "premise") => Goal::Derived(id),
                (direction @ Goal::Direction(_), "fact" | "witness") => direction,
                (other, _) => other.descendant(next),
            };
        }
        let finish = self.one(node, "finish").expect("proof conclusion");
        let first = self.children(finish)[0];
        let form = if self.children(first).is_empty() {
            self.text(first)
        } else {
            self.kind(first)
        }
        .to_owned();
        let step = self.step(finish, &form, owner, scope);
        if let Goal::Written(target) = &current {
            self.edge(&step, "writtenGoal", target);
        }
        match form.as_str() {
            "chain" => self.chain(first, scope, &step, current.target()),
            "cases" | "induction" | "parts" | "directions" => {
                self.branches(first, scope, &step, &current)
            }
            "by" => self.reason(self.children(finish)[1], scope, &step),
            _ => self.contents(finish, scope, Some(&step)),
        }
    }
}
