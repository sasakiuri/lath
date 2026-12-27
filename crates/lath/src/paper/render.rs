//! Iterate the formal graph in manuscript order. Keep a range for every
//! displayed mathematical expression and every statement/prose item.
use super::latex::{identifier, text, ty, PREAMBLE};
use super::{field, problem, Graph, Index, Result};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fmt::Write;

const STATES: [&str; 5] = [
    "verified",
    "conditional",
    "incomplete",
    "unavailable",
    "rejected",
];
const LIMIT: usize = 32 * 1024 * 1024;

pub(super) fn heading(
    g: &Graph<'_>,
    id: &str,
    claim: &Value,
) -> Result<(&'static str, usize, &'static str)> {
    let node = g.nodes[id];
    let title = match field(node, "form") {
        "definition" => "Definition",
        "theorem" => "Theorem",
        "lemma" => "Lemma",
        "conjecture" => "Conjecture",
        "axiom" => "Axiom",
        _ => return Err(g.error(id, "formula")),
    };
    let (level, status) = match claim["state"].as_str() {
        Some("verified") if claim["verified"] == true => (0, "Verified"),
        Some("conditional") => (1, "Conditional"),
        Some("axiom") if claim["authorized"] == true => (1, "Authorized axiom"),
        Some("axiom") => (4, "Unapproved axiom"),
        Some("incomplete") => (2, "Incomplete"),
        Some("conjecture") => (2, "Conjecture"),
        Some("unavailable") => (3, "Verification unavailable"),
        Some("rejected") => (4, "Rejected"),
        _ => return Err(g.error(id, "evidence")),
    };
    Ok((title, level, status))
}

#[derive(Default)]
struct Paper {
    tex: String,
    formulas: Vec<Value>,
    items: Vec<Value>,
    citations: Vec<Value>,
    references: Vec<Value>,
    severity: usize,
    results: usize,
}

impl Paper {
    fn bound(&self) -> Result<()> {
        if self.tex.len() > LIMIT {
            return Err(problem("limit", "paper size"));
        }
        Ok(())
    }

    fn formula(&mut self, g: &Graph<'_>, owner: &str, role: &str, id: &str) -> Result<()> {
        let tex = g.formula(id, 0)?;
        let typ = field(g.nodes[id], "type");
        if matches!(role, "formula" | "proposition" | "conclusion") && typ != "Prop" {
            return Err(g.error(id, "formula"));
        }
        let start = self.tex.len();
        self.tex.push_str(&tex);
        self.formulas.push(json!({
            "unit":g.unit.name,"revision":g.unit.link["revision"],
            "id":id,"source":g.range(id),"generated":[start,self.tex.len()],
            "tex":tex,"type":typ,"role":role,"owner":owner
        }));
        self.bound()
    }

    fn relation(&mut self, g: &Graph<'_>, id: &str, role: &str) -> Result<()> {
        self.formula(g, id, role, g.one(id, role)?)
    }

    fn hypothesis(&mut self, g: &Graph<'_>, id: &str) -> Result<()> {
        let key = identifier(field(g.nodes[id], "name"));
        write!(self.tex, r"\textit{{Hypothesis}} \({key} : ").unwrap();
        self.relation(g, id, "proposition")?;
        self.tex.push_str(r"\). ");
        Ok(())
    }

    fn definition(&mut self, g: &Graph<'_>, id: &str) -> Result<()> {
        let row = g.nodes[id];
        let name = identifier(field(row, "name"));
        let kind = ty(field(row, "type"))?;
        write!(self.tex, r"\({name} : {kind}\). \[ {name}").unwrap();
        let mut set = false;
        match g.targets(id, "binds") {
            [] => self.tex.push_str(" = "),
            [binder] => {
                let parameter = g.nodes[binder];
                let key = identifier(field(parameter, "name"));
                match field(parameter, "role") {
                    "set_element" => {
                        set = true;
                        let domain = ty(field(parameter, "type"))?;
                        write!(self.tex, r" = \{{{key} \in {domain} \mid ").unwrap();
                    }
                    "parameter" => write!(self.tex, "({key}) = ").unwrap(),
                    _ => return Err(g.error(id, "formula")),
                }
            }
            _ => return Err(g.error(id, "formula")),
        }
        self.relation(g, id, "body")?;
        if set {
            self.tex.push_str(r"\}")
        }
        self.tex.push_str(" \\]\n");
        Ok(())
    }

    fn declaration(&mut self, g: &Graph<'_>, id: &str, n: usize, claim: &Value) -> Result<()> {
        let node = g.nodes[id];
        let (title, level, status) = heading(g, id, claim)?;
        self.results += 1;
        self.severity = self.severity.max(level);
        let key = text(field(claim, "id"));
        writeln!(self.tex,r"\par\medskip\noindent\refstepcounter{{lathitem}}\label{{L{n}}}\textbf{{{title} {n}}} \textit{{({key})}}\hfill\textsf{{{status}}}\par\nobreak\noindent").unwrap();
        if claim["state"] == "conditional" {
            let names = claim["axioms"]
                .as_array()
                .filter(|a| !a.is_empty())
                .ok_or_else(|| g.error(id, "evidence"))?
                .iter()
                .map(|v| text(v.as_str().unwrap()))
                .collect::<Vec<_>>();
            writeln!(self.tex, r"Subject to {}.\par\noindent", names.join(", ")).unwrap();
        }
        if node["form"] == "definition" {
            return self.definition(g, id);
        }
        for &key in g.targets(id, "binds") {
            let binder = g.nodes[key];
            if binder["role"] == "premise" {
                self.hypothesis(g, key)?;
            } else {
                write!(
                    self.tex,
                    r"Let \({} : {}\). ",
                    identifier(field(binder, "name")),
                    ty(field(binder, "type"))?
                )
                .unwrap();
            }
        }
        self.tex.push_str(r"\[ ");
        self.relation(g, id, "conclusion")?;
        self.tex.push_str(" \\]\n");
        if !g.targets(id, "step").is_empty() {
            self.tex.push_str("\\par\\noindent\\textit{Proof.}\\quad ");
            self.proof(g, id, 0)?;
        }
        Ok(())
    }

    fn arguments(&mut self, g: &Graph<'_>, owner: &str) -> Result<()> {
        for &arg in g.targets(owner, "expression") {
            self.tex.push_str(r" \(");
            self.formula(g, owner, "expression", arg)?;
            self.tex.push_str(r"\)");
        }
        Ok(())
    }

    fn proof(&mut self, g: &Graph<'_>, owner: &str, depth: usize) -> Result<()> {
        if depth > 128 {
            return Err(g.error(owner, "limit"));
        }
        for &id in g.targets(owner, "step") {
            let row = g.nodes[id];
            let form = field(row, "form");
            if depth != 0 || g.targets(owner, "step").first() != Some(&id) {
                write!(self.tex, r"\par\noindent\hspace*{{{}em}}", depth.min(6)).unwrap();
            }
            match form {
                "comparison" => {
                    self.tex.push_str(r"\(");
                    self.relation(g, id, "left")?;
                    self.tex.push_str(match field(row, "op") {
                        "=" => " = ",
                        "<" => " < ",
                        "≤" => r" \le ",
                        _ => return Err(g.error(id, "formula")),
                    });
                    self.relation(g, id, "right")?;
                    self.tex.push_str(r"\) ");
                }
                "assume" => self.hypothesis(g, g.one(id, "binds")?)?,
                "have" => {
                    let key = g.one(id, "binds")?;
                    write!(
                        self.tex,
                        r"Have \({} : ",
                        identifier(field(g.nodes[key], "name"))
                    )
                    .unwrap();
                    self.relation(g, key, "proposition")?;
                    self.tex.push_str(r"\) ");
                }
                "choose" | "take" => {
                    self.tex
                        .push_str(if form == "choose" { "Choose " } else { "Take " });
                    for key in g
                        .targets(id, "instantiates")
                        .iter()
                        .chain(g.targets(id, "binds"))
                    {
                        write!(self.tex, r"\({}\)", identifier(field(g.nodes[key], "name")))
                            .unwrap();
                    }
                    if form == "choose" {
                        self.tex.push_str(r" \(= ");
                        self.relation(g, id, "witness")?;
                        self.tex.push_str(r"\)");
                    }
                }
                "by" => (),
                "since" => {
                    let [premise, middle, last] = g.targets(id, "expression") else {
                        return Err(g.error(id, "formula"));
                    };
                    for (lead, &key) in
                        [("Since ", premise), (", ", middle), (". Therefore ", last)]
                    {
                        write!(self.tex, r"{lead}\(").unwrap();
                        self.formula(g, id, "expression", key)?;
                        self.tex.push_str(r"\)");
                    }
                }
                _ => {
                    self.tex.push_str(match form {
                        "conclusion" => "Thus",
                        "parts" => "Prove both parts",
                        "directions" => "Prove both directions",
                        "cases" => "Cases on",
                        "induction" => "Induction on",
                        "chain" => "Calculation",
                        "contradiction" => "Hypothesis for contradiction",
                        "obtain" => "Obtain",
                        "prove" if row["side"] == "left" => "Prove the left alternative",
                        "prove" => "Prove the right alternative",
                        _ => return Err(g.error(id, "formula")),
                    });
                    for &key in g.targets(id, "binds") {
                        write!(
                            self.tex,
                            r" \({}\)",
                            identifier(field(g.nodes[key], "name"))
                        )
                        .unwrap();
                    }
                    if form == "obtain" {
                        self.tex.push_str(" from")
                    }
                    for &key in g.targets(id, "uses") {
                        write!(
                            self.tex,
                            r" \({}\)",
                            identifier(field(g.nodes[key], "name"))
                        )
                        .unwrap();
                    }
                    self.arguments(g, id)?;
                }
            }
            for &reason in g.targets(id, "reason") {
                let why = g.nodes[reason];
                if why["form"] == "unfinished" {
                    let evidence = text(field(why, "value"));
                    write!(self.tex, r"\textbf{{Open hole}} \texttt{{{evidence}}}").unwrap();
                } else {
                    // Preserve the application layout while replacing each
                    // mathematical argument with exactly one typed rendering.
                    self.tex.push_str(r"by \textit{");
                    let [mut cursor, end] = g.range(reason);
                    for &arg in g.targets(reason, "expression") {
                        let [a, b] = g.range(arg);
                        if a < cursor || b > end {
                            return Err(g.error(reason, "formula"));
                        }
                        self.tex.push_str(&text(&g.unit.source[cursor..a]));
                        self.tex.push_str(r"\(");
                        self.formula(g, reason, "expression", arg)?;
                        self.tex.push_str(r"\)");
                        cursor = b;
                    }
                    self.tex.push_str(&text(&g.unit.source[cursor..end]));
                    self.tex.push('}');
                }
            }
            self.tex.push_str(".\n");
            self.proof(g, id, depth + 1)?;
            for (i, &branch) in g.targets(id, "branch").iter().enumerate() {
                let label = match (form, i) {
                    ("directions", 0) => "Forward",
                    ("directions", _) => "Backward",
                    ("induction", 0) => "Base case",
                    ("induction", _) => "Successor",
                    ("parts", 0) => "First part",
                    ("parts", _) => "Second part",
                    (_, 0) => "First case",
                    _ => "Second case",
                };
                write!(self.tex, r"\par\noindent\textit{{{label}.}}").unwrap();
                for &binder in g.targets(branch, "binds") {
                    let b = g.nodes[binder];
                    let role = if b["type"] == "Proof" {
                        "Hypothesis"
                    } else {
                        "Let"
                    };
                    write!(self.tex, r" {role} \({}\).", identifier(field(b, "name"))).unwrap();
                }
                self.proof(g, branch, depth + 1)?;
            }
            self.bound()?;
        }
        Ok(())
    }

    fn write_item(
        &mut self,
        g: &Graph<'_>,
        index: &Index,
        claims: &BTreeMap<String, Value>,
        row: &Value,
    ) -> Result<()> {
        let id = field(row, "id");
        let form = field(row, "form");
        let raw = field(
            row,
            if row["kind"] == "declaration" {
                "name"
            } else {
                "value"
            },
        );
        let value = text(raw);
        let start = self.tex.len();
        let mut record = json!({"id":id,"unit":g.unit.name,"revision":g.unit.link["revision"],
            "form":form,"source":g.range(id),"value":raw});
        match form {
            "title" => writeln!(
                self.tex,
                r"\begin{{center}}\LARGE\bfseries {value}\end{{center}}"
            )
            .unwrap(),
            "author" => {
                writeln!(self.tex, r"\begin{{center}}\large {value}\end{{center}}").unwrap()
            }
            "abstract" => writeln!(self.tex, r"\begin{{abstract}}{value}\end{{abstract}}").unwrap(),
            "section" => writeln!(self.tex, r"\section*{{{value}}}").unwrap(),
            "subsection" => writeln!(self.tex, r"\subsection*{{{value}}}").unwrap(),
            "prose" => writeln!(self.tex, r"\par {value}\par").unwrap(),
            "reference" => {
                let target = g.reference(id)?;
                let label = format!("L{}", index.labels[&target]);
                writeln!(
                    self.tex,
                    r"\par\noindent See \textit{{{}}}~(\ref{{{label}}}).",
                    text(&target)
                )
                .unwrap();
                record["target"] = json!(target);
                record["label"] = json!(label);
            }
            "cite" => {
                let entry = index.bibliography.as_ref().unwrap().index[raw];
                writeln!(self.tex, r"\par\noindent See \cite{{B{entry}}}.").unwrap();
                record["entry"] = json!(entry);
                record["key"] = json!(raw);
            }
            "bibliography" => {
                let book = index.bibliography.as_ref().unwrap();
                writeln!(
                    self.tex,
                    r"\begin{{thebibliography}}{{{}}}",
                    book.entries.len()
                )
                .unwrap();
                for (i, (_, entry)) in book.entries.iter().enumerate() {
                    writeln!(self.tex, r"\bibitem{{B{i}}} {}", text(entry)).unwrap();
                    self.bound()?;
                }
                self.tex.push_str("\\end{thebibliography}\n");
            }
            _ => {
                let key = g.qualified(raw);
                let n = index.labels[&key];
                record["label"] = json!(format!("L{n}"));
                if form == "equation" {
                    writeln!(self.tex,r"\par\noindent\refstepcounter{{lathitem}}\label{{L{n}}}\textit{{Display {n}}} ({value})").unwrap();
                    self.tex.push_str(r"\[ ");
                    self.relation(g, id, "formula")?;
                    self.tex.push_str(" \\]\n");
                } else {
                    let claim = claims.get(&key).ok_or_else(|| g.error(id, "evidence"))?;
                    self.declaration(g, id, n, claim)?;
                    record["claim"] = json!(key);
                    record["state"] = claim["state"].clone();
                }
            }
        }
        record["generated"] = json!([start, self.tex.len()]);
        match form {
            "reference" => self.references.push(record.clone()),
            "cite" => self.citations.push(record.clone()),
            _ => (),
        }
        self.items.push(record);
        self.bound()
    }
}

pub(super) fn document(
    graphs: &[Graph<'_>],
    index: &Index,
    claims: &BTreeMap<String, Value>,
) -> Result<Value> {
    let mut out = Paper {
        tex: PREAMBLE.to_owned(),
        ..Paper::default()
    };
    for graph in graphs {
        for row in graph.items() {
            out.write_item(graph, index, claims, row)?;
        }
    }
    out.tex.push_str("\\end{document}\n");
    if out.results == 0 {
        out.severity = 2;
    }
    let state = STATES[out.severity];
    Ok(
        json!({"tex":out.tex,"formulas":out.formulas,"items":out.items,
        "citations":out.citations,"references":out.references,"state":state,
        "verified":state=="verified"}),
    )
}
