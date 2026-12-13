//! One-step theorem retrieval against typed source obligations. A match is
//! only a suggestion, including when every prerequisite has a local witness.

use crate::{mir, settings, Error};
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

const CATALOG: &str = include_str!("../../../docs/specification/theorem-index.json");
const DEPTH: usize = 8;
type Key = Vec<String>;
type Substitution<'a> = BTreeMap<&'a str, &'a Value>;
type Checked<T> = Result<T, &'static str>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Catalog {
    format: String,
    version: u8,
    lean: String,
    mathlib: String,
    theorems: Vec<Theorem>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Theorem {
    name: String,
    conclusion: Value,
    prerequisites: Vec<Value>,
}

fn string(v: &Value) -> &str {
    v.as_str()
        .expect("resolved MIR or validated catalog string")
}

fn parts(v: &Value) -> &[Value] {
    v.as_array()
        .expect("resolved MIR or validated catalog term")
}

// In addition to the Lean fixture check, require internal agreement with
// the resolver's operation catalog. No new overloads can enter via the index.
fn validate<'a>(v: &'a Value, vars: &mut BTreeMap<&'a str, &'a str>) -> Option<&'a str> {
    let [op, typ, args @ ..] = v.as_array()?.as_slice() else {
        return None;
    };
    let (op, typ) = (op.as_str()?, typ.as_str()?);
    match (op, args) {
        ("var", [name]) => {
            let name = name.as_str()?;
            if name.is_empty() || vars.insert(name, typ).is_some_and(|prior| prior != typ) {
                return None;
            }
        }
        ("number", [n]) if matches!(typ, "ℕ" | "ℝ") => {
            let n = n.as_str()?;
            if n.is_empty() || !n.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
        }
        _ => {
            let inputs = args
                .iter()
                .map(|a| validate(a, vars))
                .collect::<Option<Vec<_>>>()?;
            if mir::signature(op, &inputs)? != typ {
                return None;
            }
        }
    }
    Some(typ)
}

// Select by the full outer operation signature. Keep the operand order,
// scalar domains and explicit embeddings when matching below this key.
fn key(term: &Value) -> Key {
    let op = string(&term[0]);
    let mut signature = vec![op.to_owned()];
    match op {
        "reference" | "number" => {}
        "∀" | "∃" => signature.extend([string(&term[3]).into(), "Prop".into()]),
        _ => signature.extend(parts(term)[2..].iter().map(|x| string(&x[1]).into())),
    }
    signature.push(string(&term[1]).into());
    signature
}

#[derive(Clone)]
struct Rule<'a> {
    id: String,
    name: &'a str,
    local: bool,
    conclusion: &'a Value,
    prerequisites: Vec<&'a Value>,
    variables: BTreeSet<&'a str>,
}

type Index<'a> = BTreeMap<Key, Vec<Rule<'a>>>;

impl Catalog {
    fn index(&self) -> Option<Index<'_>> {
        let manifest: Value =
            serde_json::from_str(include_str!("../../../lake-manifest.json")).ok()?;
        let mut libraries = manifest["packages"]
            .as_array()?
            .iter()
            .filter(|p| p["name"] == "mathlib");
        if self.format != "lath.index"
            || self.version != 1
            || self.lean != include_str!("../../../lean-toolchain").trim()
            || libraries.next()?["rev"] != self.mathlib
            || libraries.next().is_some()
            || self.theorems.is_empty()
        {
            return None;
        }
        let mut index = Index::new();
        for (position, item) in self.theorems.iter().enumerate() {
            let mut vars = BTreeMap::new();
            for term in std::iter::once(&item.conclusion).chain(&item.prerequisites) {
                if validate(term, &mut vars)? != "Prop" || item.conclusion[0] == "var" {
                    return None;
                }
            }
            let group = index.entry(key(&item.conclusion)).or_default();
            if item.name.is_empty() || group.iter().any(|row| row.name == item.name) {
                return None;
            }
            group.push(Rule {
                name: &item.name,
                id: format!("theorem:{}:{position}", item.name),
                local: false,
                variables: vars.into_keys().collect(),
                conclusion: &item.conclusion,
                prerequisites: item.prerequisites.iter().collect(),
            });
        }
        Some(index)
    }
}

#[derive(Default)]
struct Context<'a> {
    rules: Index<'a>,
    facts: BTreeMap<Key, Vec<(&'a str, &'a Value)>>,
}

fn quantified(v: &Value) -> bool {
    matches!(v[0].as_str(), Some("∀" | "∃"))
        || parts(v)
            .iter()
            .skip(2)
            .any(|arg| arg.is_array() && quantified(arg))
}

impl<'a> Context<'a> {
    fn new(item: &'a Value, names: &BTreeMap<&str, &'a str>) -> Self {
        let mut ctx = Context::default();
        for (id, prop) in item["premises"].as_object().unwrap() {
            ctx.facts.entry(key(prop)).or_default().push((id, prop));
            let mut rule = Rule {
                id: id.clone(),
                name: names[id.as_str()],
                local: true,
                variables: BTreeSet::new(),
                conclusion: prop,
                prerequisites: Vec::new(),
            };
            for depth in 0..=DEPTH {
                let body = rule.conclusion;
                ctx.rules.entry(key(body)).or_default().push(rule.clone());
                if depth == DEPTH {
                    break;
                }
                match string(&body[0]) {
                    "→" => {
                        rule.prerequisites.push(&body[2]);
                        rule.conclusion = &body[3];
                    }
                    // Never bind a metavariable to a term under a quantifier.
                    // Nested quantified statements remain exact local facts.
                    "∀" if !quantified(&body[4]) => {
                        rule.variables.insert(string(&body[2]));
                        rule.conclusion = &body[4];
                    }
                    _ => break,
                }
            }
        }
        for facts in ctx.facts.values_mut() {
            facts.sort_by_key(|(id, _)| *id);
        }
        ctx
    }

    fn facts(&self, term: &Value) -> &[(&'a str, &'a Value)] {
        self.facts.get(&key(term)).map_or(&[], Vec::as_slice)
    }
}

impl<'a> Rule<'a> {
    fn variable(&self, pattern: &'a Value) -> Option<&'a str> {
        match string(&pattern[0]) {
            "var" => Some(string(&pattern[2])),
            "reference" if self.variables.contains(string(&pattern[2])) => {
                Some(string(&pattern[2]))
            }
            _ => None,
        }
    }

    fn matches(&self, pattern: &'a Value, term: &'a Value, subst: &mut Substitution<'a>) -> bool {
        if pattern[1] != term[1] {
            return false;
        }
        if let Some(name) = self.variable(pattern) {
            return match subst.get(name) {
                Some(prior) => mir::alpha(prior, term),
                None => {
                    subst.insert(name, term);
                    true
                }
            };
        }
        if pattern[0] != term[0] {
            return false;
        }
        match string(&pattern[0]) {
            "reference" | "number" | "∀" | "∃" => mir::alpha(pattern, term),
            _ => {
                let (p, t) = (parts(pattern), parts(term));
                p.len() == t.len()
                    && p.iter()
                        .zip(t)
                        .skip(2)
                        .all(|(a, b)| self.matches(a, b, subst))
            }
        }
    }

    // A local antecedent can repeat one quantified variable many times.
    // Bound the repeated terms before allocating any expanded prerequisite.
    // The complete, serialized row is charged separately after matching.
    fn expansion_fits(
        &self,
        term: &'a Value,
        subst: &Substitution<'a>,
        left: &mut usize,
    ) -> Checked<()> {
        if let Some(name) = self.variable(term) {
            *left = left
                .checked_sub(serde_json::to_vec(subst[name]).unwrap().len())
                .ok_or("search.limit")?;
        } else {
            for child in parts(term).iter().skip(2).filter(|arg| arg.is_array()) {
                self.expansion_fits(child, subst, left)?;
            }
        }
        Ok(())
    }

    fn instantiate(&self, pattern: &'a Value, subst: &Substitution<'a>) -> Value {
        if let Some(name) = self.variable(pattern) {
            return subst[name].clone();
        }
        let [op, typ, args @ ..] = parts(pattern) else {
            unreachable!()
        };
        let mut result = vec![op.clone(), typ.clone()];
        result.extend(args.iter().map(|a| {
            if a.is_array() {
                self.instantiate(a, subst)
            } else {
                a.clone()
            }
        }));
        Value::Array(result)
    }
}

struct Work {
    remaining: u16,
}

impl Work {
    fn charge(&mut self) -> Checked<()> {
        self.remaining = self.remaining.checked_sub(1).ok_or("search.exhausted")?;
        Ok(())
    }
}

struct Candidate {
    missing: usize,
    local: bool,
    count: usize,
    substitution: String,
    row: Value,
}

impl Candidate {
    fn order(&self) -> (usize, bool, usize, &str, &str, &str) {
        (
            self.missing,
            !self.local,
            self.count,
            string(&self.row["name"]),
            string(&self.row["id"]),
            &self.substitution,
        )
    }
}

fn retrieve<'a>(
    item: &'a Value,
    index: &Index<'a>,
    names: &BTreeMap<&str, &'a str>,
    work: &mut Work,
    space: &mut usize,
) -> Checked<Vec<Value>> {
    work.charge()?;
    let ctx = Context::new(item, names);
    let target = &item["goal"];
    let head = key(target);
    let mut candidates = vec![];
    for rule in ctx
        .rules
        .get(&head)
        .into_iter()
        .chain(index.get(&head))
        .flatten()
    {
        work.charge()?;
        let mut initial = Substitution::new();
        if !rule.matches(rule.conclusion, target, &mut initial) {
            continue;
        }
        // A transitive rule's intermediate point need not occur in its
        // conclusion. Ground it from either edge in the frozen context.
        let mut choices = vec![];
        if initial.len() == rule.variables.len() {
            choices.push(initial);
        } else {
            for p in &rule.prerequisites {
                for (_, fact) in ctx.facts(p) {
                    work.charge()?;
                    let mut next = initial.clone();
                    if rule.matches(p, fact, &mut next) && next.len() == rule.variables.len() {
                        choices.push(next);
                    }
                }
            }
        }
        let mut seen = BTreeSet::new();
        for subst in choices {
            work.charge()?;
            let substitution = serde_json::to_string(&subst).unwrap();
            if !seen.insert(substitution.clone()) {
                continue;
            }
            let mut left = space
                .checked_sub(substitution.len())
                .ok_or("search.limit")?;
            for p in &rule.prerequisites {
                rule.expansion_fits(p, &subst, &mut left)?;
            }
            let mut prerequisites = vec![];
            let mut evidence = vec![];
            let mut missing = vec![];
            for p in &rule.prerequisites {
                let need = rule.instantiate(p, &subst);
                let mut witness = None;
                for &(id, fact) in ctx.facts(&need) {
                    work.charge()?;
                    if mir::alpha(&need, fact) {
                        witness = Some(id);
                        break;
                    }
                }
                evidence.push(witness);
                if witness.is_none() {
                    missing.push(need.clone());
                }
                prerequisites.push(need);
            }
            let mut row = json!({
                "id":rule.id, "name":rule.name, "kind":if rule.local {"local"} else {"theorem"},
                "substitutions":subst, "evidence":evidence,
            });
            let count = prerequisites.len();
            let absent = missing.len();
            row["prerequisites"] = Value::Array(prerequisites);
            row["missing"] = Value::Array(missing);
            *space = space
                .checked_sub(serde_json::to_vec(&row).unwrap().len())
                .ok_or("search.limit")?;
            candidates.push(Candidate {
                missing: absent,
                local: rule.local,
                count,
                substitution,
                row,
            });
        }
    }
    candidates.sort_by(|a, b| a.order().cmp(&b.order()));
    Ok(candidates
        .into_iter()
        .enumerate()
        .map(|(position, mut c)| {
            c.row["rank"] = json!(position + 1);
            c.row
        })
        .collect())
}

// Resolution records the obligations under which an author wrote each step.
// Only hypotheses in the current branch can act as local evidence here.
// A previous theorem or a "have" must first supply verified proof evidence.
// A case or witness inherits the dependency of its elimination step.
fn hypotheses(mir: &Value) -> BTreeSet<&str> {
    let mut owners = BTreeMap::new();
    let mut uses = BTreeMap::new();
    let mut targets = BTreeMap::new();
    for edge in parts(&mir["edges"]) {
        let (from, to) = (string(&edge["from"]), string(&edge["to"]));
        match string(&edge["role"]) {
            "binds" | "branch" => {
                owners.insert(to, from);
            }
            "uses" => {
                uses.insert(from, to);
            }
            "refers" => {
                targets.insert(from, to);
            }
            _ => {}
        }
    }
    let mut available = BTreeSet::new();
    // Source order ensures that any premise supplying a case split or an
    // existential elimination was classified before its child bindings.
    for node in parts(&mir["nodes"]) {
        if node["kind"] != "binder" {
            continue;
        }
        let id = string(&node["id"]);
        let Some(role) = node["role"].as_str() else {
            continue;
        };
        let enabled = match role {
            "premise" | "contradiction" | "induction" => true,
            "case" | "property" => {
                let owner = owners.get(id);
                let action = if role == "case" {
                    owner.and_then(|key| owners.get(key))
                } else {
                    owner
                };
                action
                    .and_then(|key| uses.get(key))
                    .and_then(|key| targets.get(key))
                    .is_some_and(|target| available.contains(target))
            }
            _ => false,
        };
        if enabled {
            available.insert(id);
        }
    }
    available
}

fn restrict_premises(goal: &mut Value, available: &BTreeSet<&str>) {
    let facts = goal["premises"].as_object_mut().unwrap();
    let deferred: Vec<_> = facts
        .keys()
        .filter(|id| !available.contains(id.as_str()))
        .cloned()
        .collect();
    let mut pending = serde_json::Map::new();
    for id in deferred {
        if let Some(term) = facts.remove(&id) {
            pending.insert(id, term);
        }
    }
    goal["deferredPremises"] = Value::Object(pending);
}

/// Resolve the supplied source internally. No public path accepts an external
/// graph, obligation, declaration outcome or theorem signature as evidence.
pub fn search(source: &str, unit: &str, budget: u16) -> Result<Value, Error> {
    if budget > 4096 {
        return Err(Error::new(0, "search budget exceeds 4096"));
    }
    let catalog: Catalog =
        serde_json::from_str(CATALOG).map_err(|_| Error::new(0, "invalid theorem catalog"))?;
    let index = catalog
        .index()
        .ok_or_else(|| Error::new(0, "invalid theorem signature or pin"))?;
    let mut resolution = mir::resolve(source, unit)?;
    let (holes, diagnostics): (Vec<_>, Vec<_>) = resolution["diagnostics"]
        .as_array_mut()
        .unwrap()
        .drain(..)
        .partition(|d| d["code"] == "proof.hole");
    let mut goals = vec![];
    if diagnostics.is_empty() {
        let names: BTreeMap<_, _> = resolution["mir"]["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|n| Some((n["id"].as_str()?, n["name"].as_str()?)))
            .collect();
        let available = hypotheses(&resolution["mir"]);
        let mut space = 16 * 1024 * 1024;
        for item in resolution["obligations"].as_array().unwrap() {
            let mut goal = item.clone();
            restrict_premises(&mut goal, &available);
            let mut work = Work { remaining: budget };
            let (rows, errors) = match retrieve(&goal, &index, &names, &mut work, &mut space) {
                Ok(rows) if rows.is_empty() => (rows, json!([{"code":"search.no_match"}])),
                Ok(rows) => (rows, json!([])),
                Err(code) => (vec![], json!([{"code":code}])),
            };
            goal["candidates"] = Value::Array(rows);
            goal["budget"] = json!(budget);
            goal["work"] = json!(budget - work.remaining);
            goal["diagnostics"] = errors;
            goals.push(goal);
        }
    }
    let mut report = json!({
        "verified":false,"unit":unit,"revision":settings::sha256(source.as_bytes()),
        "lean":catalog.lean,"mathlib":catalog.mathlib,"index":settings::sha256(CATALOG.as_bytes()),
        "diagnostics":diagnostics,"openHoles":holes
    });
    report["goals"] = Value::Array(goals);
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    const CHAIN: &str = "lemma demo\nlet x, y, z ∈ ℝ\nassume xy : x ≤ y\nassume yz : y ≤ z\nshow x ≤ z\nproof\nby ?link\nend";

    #[test]
    fn grounded_transitivity_has_distinct_obligations_and_no_proof() {
        let report = search(CHAIN, "Main", 512).unwrap();
        assert_eq!(report["verified"], false);
        assert_eq!(report["openHoles"][0]["code"], "proof.hole");
        let goal = &report["goals"][0];
        let first = &goal["candidates"][0];
        assert_eq!(first["name"], "le_trans");
        assert_eq!(first["rank"], 1);
        assert_eq!(first["missing"], json!([]));
        assert_eq!(first["substitutions"]["b"], first["prerequisites"][0][3]);
        assert_eq!(first["substitutions"]["b"], first["prerequisites"][1][2]);
        for i in 0..2 {
            let id = string(&first["evidence"][i]);
            assert_eq!(goal["premises"][id], first["prerequisites"][i]);
        }
        let short = CHAIN.replace("assume xy : x ≤ y\n", "");
        let partial = search(&short, "Main", 512).unwrap();
        let link = parts(&partial["goals"][0]["candidates"])
            .iter()
            .find(|row| row["name"] == "le_trans")
            .unwrap();
        assert_eq!(link["evidence"][0], Value::Null);
        assert_eq!(link["missing"][0], link["prerequisites"][0]);
    }

    #[test]
    fn exhaustion_and_invalid_input_cannot_supply_a_shortlist() {
        let report = search(CHAIN, "Main", 512).unwrap();
        let work = report["goals"][0]["work"].as_u64().unwrap() as u16;
        for limit in [0, 1, work - 1] {
            let partial = search(CHAIN, "Main", limit).unwrap();
            let goal = &partial["goals"][0];
            assert_eq!(goal["work"], limit);
            assert_eq!(goal["candidates"], json!([]));
            assert_eq!(goal["diagnostics"][0]["code"], "search.exhausted");
        }
        assert!(search(CHAIN, "Main", 4097).is_err());
        let bad = search(&CHAIN.replace("x ≤ z", "x ≤ unknown"), "Main", 512).unwrap();
        assert!(!parts(&bad["diagnostics"]).is_empty());
        assert_eq!(bad["goals"], json!([]));
    }

    #[test]
    fn specialization_preserves_explicit_embedding_and_domain() {
        let source = "lemma test\nlet n : ℕ\nassume h : ∀ a : ℝ, a = a\nshow (↑n : ℝ) = (↑n : ℝ)\nproof\nby ?h\nend";
        let report = search(source, "Main", 512).unwrap();
        let candidate = &report["goals"][0]["candidates"][0];
        assert_eq!(candidate["name"], "h");
        let argument = candidate["substitutions"]
            .as_object()
            .unwrap()
            .values()
            .next()
            .unwrap();
        assert_eq!(argument[0], "↑");
        assert_eq!(argument[2][1], "ℕ");
        let natural = search(&source.replace("(↑n : ℝ)", "n"), "Main", 512).unwrap();
        assert_eq!(natural["goals"][0]["candidates"][0]["name"], "Eq.refl");
    }

    #[test]
    fn repeated_arguments_are_bounded_before_expansion() {
        let pattern = json!(["=", "Prop", ["var", "ℕ", "a"], ["var", "ℕ", "a"]]);
        let term = json!(["number", "ℕ", "123456"]);
        let rule = Rule {
            id: "example".into(),
            name: "example",
            local: false,
            conclusion: &pattern,
            prerequisites: vec![&pattern],
            variables: BTreeSet::from(["a"]),
        };
        let mut left = serde_json::to_vec(&term).unwrap().len();
        let subst = Substitution::from([("a", &term)]);
        assert_eq!(
            rule.expansion_fits(&pattern, &subst, &mut left),
            Err("search.limit")
        );
    }

    #[test]
    fn stale_pin_and_wrong_operand_types_are_rejected() {
        let mut catalog: Catalog = serde_json::from_str(CATALOG).unwrap();
        assert!(catalog.index().is_some());
        catalog.mathlib.push('0');
        assert!(catalog.index().is_none());
        catalog.mathlib.pop();
        catalog.theorems[0].conclusion = json!(["=", "Prop", ["var", "ℕ", "a"], ["var", "ℝ", "b"]]);
        assert!(catalog.index().is_none());
    }
}
