//! Recover a standalone source slice from the original declaration ranges.
//! Only replace whole, resolved names. Never print a formula from the MIR:
//! both the independent interpreter and the compiler must read the author's
//! formula, with the same binders, arguments, parentheses and annotations.
use super::{invalid, Unit};
use crate::{mir::premises, settings::sha256, Error};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};

type Span = [usize; 2];

fn text(v: &Value) -> Result<&str, Error> {
    v.as_str().ok_or_else(invalid)
}

fn rows(v: &Value) -> Result<&[Value], Error> {
    v.as_array().map(Vec::as_slice).ok_or_else(invalid)
}

fn span(v: &Value) -> Result<Span, Error> {
    serde_json::from_value(v["span"].clone()).map_err(|_| invalid())
}

struct Statement {
    show: usize,
    formula: Span,
    closed: bool,
    proof: Option<usize>,
}

pub(crate) struct Declaration<'a> {
    pub unit: &'a Unit,
    pub row: &'a Value,
    pub id: &'a str,
    pub name: &'a str,
    pub form: &'a str,
    pub source: Span,
    pub authorized: bool,
    pub closure: BTreeSet<usize>,
    pub direct: BTreeSet<usize>,
    pub(crate) name_span: Span,
    statement: Option<Statement>,
    pub(crate) uses: Vec<(Span, usize)>,
}

// Linker names and MIR edges must describe exactly the same substitutions.
// Source occurrences include qualified references and explicit proof uses,
// never a coincidentally equal spelling of a binder or a library constant.
fn references(
    unit: &Unit,
    syntax: &HashMap<&str, &Value>,
) -> Result<BTreeMap<Span, String>, Error> {
    let graph = &unit.resolution["mir"];
    let nodes = rows(&graph["nodes"])?
        .iter()
        .map(|n| Ok((text(&n["id"])?, n)))
        .collect::<Result<HashMap<_, _>, Error>>()?;
    let mut result = BTreeMap::new();
    for edge in rows(&graph["edges"])?
        .iter()
        .filter(|e| e["role"] == "refers")
    {
        let key = text(&edge["to"])?;
        let target = if let Some(external) = key.strip_prefix("declaration:external:") {
            if graph["external"].get(key).is_none() {
                return Err(invalid());
            }
            external.to_owned()
        } else {
            let local = nodes.get(key).ok_or_else(invalid)?;
            if local["kind"] != "declaration" {
                continue;
            }
            format!("{}.{}", unit.name, text(&local["name"])?)
        };
        let origin = &nodes.get(text(&edge["from"])?).ok_or_else(invalid)?["origin"];
        let location = span(syntax.get(text(origin)?).ok_or_else(invalid)?)?;
        if result.insert(location, target).is_some() {
            return Err(invalid());
        }
    }
    let mut linked = BTreeMap::new();
    for reference in rows(&unit.link["references"])? {
        let location @ [start, end] = span(reference)?;
        if unit.source.get(start..end) != Some(text(&reference["name"])?)
            || linked
                .insert(location, text(&reference["target"])?)
                .is_some()
        {
            return Err(invalid());
        }
    }
    // Paper links use the linker's target edges, not mathematical refers
    // edges. Every occurrence inside a declaration must agree in both views.
    for declaration in syntax.values().filter(|s| s["kind"] == "declaration") {
        let [start, end] = span(declaration)?;
        let range = [start, 0]..[end, 0];
        if !result
            .range(range.clone())
            .map(|(k, v)| (k, v.as_str()))
            .eq(linked.range(range).map(|(k, v)| (k, *v)))
        {
            return Err(invalid());
        }
    }
    Ok(result)
}

pub(crate) fn catalog<'a>(
    units: &'a [Unit],
    approvals: &[(&str, &str)],
) -> Result<Vec<Declaration<'a>>, Error> {
    let mut declarations: Vec<Declaration> = Vec::new();
    let mut ids = BTreeMap::new();
    for unit in units {
        let graph = &unit.resolution["mir"];
        if unit.link["name"] != unit.name
            || unit.link["path"] != unit.path
            || graph["revision"] != sha256(unit.source.as_bytes())
            || graph["revision"] != unit.link["revision"]
        {
            return Err(invalid());
        }
        let approved = premises::approved_ids(graph, approvals);
        let syntax = rows(&graph["syntax"])?
            .iter()
            .map(|s| Ok((text(&s["id"])?, s)))
            .collect::<Result<HashMap<_, _>, Error>>()?;
        let node = |key: &Value| syntax.get(text(key)?).copied().ok_or_else(invalid);
        let children = |v: &Value| {
            rows(&v["children"])?
                .iter()
                .map(node)
                .collect::<Result<Vec<_>, _>>()
        };
        let refs = references(unit, &syntax)?;
        let mut linked = rows(&unit.link["declarations"])?.iter();
        let mut wrappers = rows(&graph["syntax"])?
            .iter()
            .filter(|s| s["kind"] == "declaration");
        for original in rows(&graph["nodes"])?
            .iter()
            .filter(|n| n["kind"] == "declaration")
        {
            let wrapper = wrappers.next().ok_or_else(invalid)?;
            let row = linked.next().ok_or_else(invalid)?;
            let id = text(&row["id"])?;
            let name = text(&row["name"])?;
            let form = text(&row["form"])?;
            let source @ [start, end] = span(wrapper)?;
            let payload = node(&original["origin"])?;
            if original["name"] != name
                || original["form"] != form
                || original["status"] != "unchecked"
                || id != format!("{}.{name}", unit.name)
                || rows(&wrapper["children"])?.last() != Some(&payload["id"])
                || unit.source.get(start..end).is_none()
            {
                return Err(invalid());
            }
            let parts = children(payload)?;
            let (name_span, statement) = if form == "definition" {
                (span(parts.get(1).ok_or_else(invalid)?)?, None)
            } else {
                let statement = parts
                    .iter()
                    .find(|s| s["kind"] == "statement")
                    .ok_or_else(invalid)?;
                let items = children(statement)?;
                let [label, _, bindings @ .., show, formula, _] = items.as_slice() else {
                    return Err(invalid());
                };
                let [a, b] = span(show)?;
                if unit.source.get(a..b) != Some("show") || formula["kind"] != "formula" {
                    return Err(invalid());
                }
                let proof = parts
                    .iter()
                    .find(|s| s["kind"] == "proof")
                    .map(|s| span(s))
                    .transpose()?
                    .map(|p| p[0]);
                (
                    span(label)?,
                    Some(Statement {
                        show: a,
                        formula: span(formula)?,
                        closed: bindings.is_empty(),
                        proof,
                    }),
                )
            };
            if unit.source.get(name_span[0]..name_span[1]) != Some(name) {
                return Err(invalid());
            }
            let mut uses = Vec::new();
            let mut direct = BTreeSet::new();
            let mut closure = BTreeSet::new();
            for (&location, target) in refs.range([start, 0]..[end, 0]) {
                let dep: usize = *ids.get(target.as_str()).ok_or_else(invalid)?;
                uses.push((location, dep));
                direct.insert(dep);
                closure.insert(dep);
                closure.extend(&declarations[dep].closure);
            }
            let names = |items: &BTreeSet<usize>| {
                json!(items
                    .iter()
                    .map(|&i| declarations[i].id)
                    .collect::<BTreeSet<_>>())
            };
            if names(&direct) != row["dependencies"]
                || names(&closure) != row["closure"]
                || ids.insert(id, declarations.len()).is_some()
            {
                return Err(invalid());
            }
            declarations.push(Declaration {
                unit,
                row,
                id,
                name,
                form,
                source,
                direct,
                closure,
                uses,
                name_span,
                statement,
                authorized: approved.contains(text(&original["id"])?),
            });
        }
        if wrappers.next().is_some() || linked.next().is_some() {
            return Err(invalid());
        }
    }
    // The approval format names a revision and local label. If two modules
    // have that same identity, the caller has not selected a unique axiom.
    let mut seen = BTreeMap::new();
    for d in declarations.iter().filter(|d| d.authorized) {
        *seen
            .entry((text(&d.unit.link["revision"])?, d.name))
            .or_insert(0usize) += 1;
    }
    for d in declarations.iter_mut().filter(|d| d.authorized) {
        d.authorized = seen[&(text(&d.unit.link["revision"])?, d.name)] == 1;
    }
    Ok(declarations)
}

pub(super) struct Projection {
    pub source: String,
    pub origins: Vec<Value>,
    pub prefix: String,
}

struct Builder<'a> {
    declarations: &'a [Declaration<'a>],
    prefix: String,
}

impl Builder<'_> {
    fn name(&self, role: &str, i: usize) -> String {
        format!("{}{role}{i}", self.prefix)
    }

    fn axioms(&self, i: usize) -> impl Iterator<Item = usize> + '_ {
        self.declarations[i]
            .closure
            .iter()
            .copied()
            .filter(|&j| self.declarations[j].form == "axiom")
    }

    fn reference(&self, i: usize) -> String {
        let role = if self.declarations[i].form == "axiom" {
            "Premise"
        } else if self.axioms(i).next().is_some() {
            "Fact"
        } else {
            "Decl"
        };
        self.name(role, i)
    }

    fn formula(&self, i: usize) -> Option<String> {
        let declaration = &self.declarations[i];
        let statement = declaration.statement.as_ref().filter(|s| s.closed)?;
        self.render(declaration, statement.formula, Vec::new())
    }

    fn render(
        &self,
        declaration: &Declaration,
        [start, end]: Span,
        mut edits: Vec<(Span, String)>,
    ) -> Option<String> {
        for &(location @ [a, b], target) in &declaration.uses {
            if a >= start && b <= end {
                edits.push((location, self.reference(target)));
            }
        }
        edits.sort_by_key(|e| e.0);
        let mut text = String::new();
        let mut previous = start;
        for ([a, b], replacement) in edits {
            text.push_str(declaration.unit.source.get(previous..a)?);
            text.push_str(&replacement);
            previous = b;
        }
        text.push_str(declaration.unit.source.get(previous..end)?);
        Some(text)
    }

    fn declaration(&self, i: usize) -> Option<(String, Value)> {
        let d = &self.declarations[i];
        // A local spelling belongs to its module. When the checking unit
        // is flattened, the target can collide with an imported Lean name
        // just as a predecessor can. Allocate both from one fresh namespace
        // and keep the original qualified ID and byte range in the origin.
        let name = self.name("Decl", i);
        let mut edits = vec![(d.name_span, name.clone())];
        let mut bindings = vec![];
        if self.axioms(i).next().is_some() {
            let s = d.statement.as_ref()?;
            let proof = s.proof?;
            let mut assumptions = String::new();
            for j in self.axioms(i) {
                let axiom = &self.declarations[j];
                if !axiom.authorized {
                    return None;
                }
                let local = self.reference(j);
                let formula = self.formula(j)?;
                assumptions.push_str(&format!("assume {local} : {formula}\n"));
                bindings.push(json!({"id":axiom.id,"revision":axiom.unit.link["revision"],
                    "source":axiom.source,"name":local,"formula":formula}));
            }
            edits.push(([s.show, s.show], assumptions));
            // A conditional predecessor must be proved in this program.
            // Supply only its own approved premises, never assume the lemma.
            let mut applications = String::new();
            for &dep in &d.direct {
                if self.axioms(dep).next().is_none() {
                    continue;
                }
                let args = self
                    .axioms(dep)
                    .map(|j| self.reference(j))
                    .collect::<Vec<_>>()
                    .join(" ");
                applications.push_str(&format!(
                    "have {} : {} by Lean {} {args}\n",
                    self.reference(dep),
                    self.formula(dep)?,
                    self.name("Decl", dep)
                ));
            }
            if !applications.is_empty() {
                edits.push(([proof, proof], applications));
            }
        }
        let source = self.render(d, d.source, edits)?;
        let origin = json!({"id":d.id,"path":d.unit.path,"revision":d.unit.link["revision"],
            "source":d.source,"name":name,"assumptions":bindings});
        Some((source, origin))
    }
}

pub(super) fn build(
    declarations: &[Declaration],
    target: usize,
    prefix: &str,
) -> Option<Projection> {
    let builder = Builder {
        declarations,
        prefix: prefix.to_owned(),
    };
    let mut source = String::new();
    let mut origins = Vec::new();
    for i in declarations[target].closure.iter().copied().chain([target]) {
        if declarations[i].form == "axiom" {
            continue;
        }
        let (part, mut origin) = builder.declaration(i)?;
        let start = source.len();
        source.push_str(&part);
        if source.len() > 4 * 1024 * 1024 {
            return None;
        }
        origin["projected"] = json!([start, source.len()]);
        origins.push(origin);
        source.push('\n');
    }
    Some(Projection {
        source,
        origins,
        prefix: builder.prefix,
    })
}
