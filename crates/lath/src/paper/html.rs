//! A single offline reading view. Fragment targets are generated from
//! manuscript order. Source strings can only supply escaped text.
mod mathml;

use super::{field, problem, render, Graph, Index, Result, Span};
use crate::settings::sha256;
use serde_json::{json, Value};
use std::{collections::BTreeMap, fmt::Write};

fn escape(text: &str) -> String {
    let mut html = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '&' => html.push_str("&amp;"),
            '<' => html.push_str("&lt;"),
            '>' => html.push_str("&gt;"),
            '"' => html.push_str("&quot;"),
            '\'' => html.push_str("&#39;"),
            // A literal CR would be normalized by the HTML parser.
            '\r' => html.push_str("&#13;"),
            _ => html.push(c),
        }
    }
    html
}

fn range(row: &Value, key: &str) -> Span {
    let pair = &row[key];
    [
        pair[0].as_u64().unwrap() as usize,
        pair[1].as_u64().unwrap() as usize,
    ]
}

fn display(item: &Value) -> bool {
    item["claim"].is_string() || item["form"] == "equation"
}

fn anchor(item: &Value, n: usize) -> String {
    if display(item) {
        field(item, "label").to_owned()
    } else if item["form"] == "bibliography" {
        "bibliography".to_owned()
    } else {
        format!("item-{n}")
    }
}

#[derive(Default)]
struct Page<'a> {
    network: Option<&'a super::preview::Network>,
    html: String,
    items: Vec<Span>,
    formulas: Vec<Span>,
    sources: Vec<Value>,
}

impl Page<'_> {
    fn bound(&self) -> Result<()> {
        if self.html.len() > 32 * 1024 * 1024 {
            return Err(problem("limit", "HTML paper size"));
        }
        Ok(())
    }

    fn header(&mut self, items: &[Value], state: &str) -> Result<()> {
        let name = items
            .iter()
            .find(|row| row["form"] == "title")
            .map(|row| field(row, "value"));
        let title = escape(name.unwrap_or("Lath manuscript"));
        let label = match state {
            "verified" => "Verified",
            "conditional" => "Conditional",
            "incomplete" => "Incomplete",
            "unavailable" => "Verification unavailable",
            "rejected" => "Rejected",
            _ => return Err(problem("evidence", "paper status")),
        };
        write!(self.html,r##"<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; base-uri 'none'; form-action 'none'">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<style>{}</style></head><body>
<a href="#article" class="skip">Skip to manuscript</a>
<header class="masthead"><div class="brand"><strong>Lath</strong><span class="kicker">Manuscript</span></div>
<span class="state" data-state="{state}">{label}</span></header>
<div class="layout"><nav id="contents" aria-label="Contents"><div class="kicker">Contents</div><ol>
"##,include_str!("html/reading.css")).unwrap();
        for (i, item) in items.iter().enumerate() {
            let (class, text) = match field(item, "form") {
                "section" | "subsection" => ("level", field(item, "value")),
                "bibliography" => ("level", "Bibliography"),
                _ if display(item) => ("entry", field(item, "value")),
                _ => continue,
            };
            writeln!(
                self.html,
                r##"<li><a class="{class}" href="#{}">{}</a></li>"##,
                anchor(item, i),
                escape(text)
            )
            .unwrap();
            self.bound()?;
        }
        if items.iter().any(display) {
            self.html
                .push_str(r##"<li><a class="level" href="#sources">Source excerpts</a></li>"##);
        }
        self.html
            .push_str(r#"</ol></nav><main id="article" tabindex="-1">"#);
        if name.is_none() {
            writeln!(self.html, "<h1>{title}</h1>").unwrap();
        }
        Ok(())
    }

    fn formula(&mut self, g: &Graph<'_>, row: &Value) -> Result<()> {
        let id = field(row, "id");
        if row["unit"] != g.unit.name
            || row["revision"] != g.unit.link["revision"]
            || g.range(id) != range(row, "source")
            || g.nodes[id]["type"] != row["type"]
        {
            return Err(g.error(id, "formula"));
        }
        let body = mathml::expression(g, id, 0)?;
        let start = self.html.len();
        write!(self.html, r#"<math xmlns="http://www.w3.org/1998/Math/MathML" data-formula="{}" data-node="{}" data-role="{}"><semantics>{body}<annotation encoding="application/x-tex">{}</annotation></semantics></math>"#,
            self.formulas.len(), escape(id),escape(field(row,"role")),escape(field(row,"tex"))).unwrap();
        self.formulas.push([start, self.html.len()]);
        self.bound()
    }

    fn hypotheses(
        &mut self,
        g: &Graph<'_>,
        id: &str,
        label: &str,
        formulas: &[Value],
    ) -> Result<()> {
        write!(self.html,r#"<section class="part" id="hyp-{label}" tabindex="-1"><h4>Hypotheses</h4><div class="terms">"#).unwrap();
        let mut rows = formulas.iter();
        let binds = g.targets(id, "binds");
        if binds.is_empty() {
            self.html.push_str("<p>No hypotheses.</p>");
        }
        for &key in binds {
            let b = g.nodes[key];
            let name = escape(field(b, "name"));
            if b["role"] == "premise" {
                let row = rows.next().ok_or_else(|| g.error(id, "formula"))?;
                if row["owner"] != key || row["role"] != "proposition" {
                    return Err(g.error(id, "formula"));
                }
                write!(self.html, "<p>Hypothesis <code>{name}</code> &nbsp; ").unwrap();
                self.formula(g, row)?;
                self.html.push_str("</p>");
            } else {
                write!(
                    self.html,
                    "<p>Let <var>{name}</var> ∈ {}.</p>",
                    escape(field(b, "type"))
                )
                .unwrap();
            }
        }
        if rows.next().is_some() {
            return Err(g.error(id, "formula"));
        }
        self.html.push_str("</div></section>");
        Ok(())
    }

    fn proof(&mut self, g: &Graph<'_>, id: &str, label: &str, formulas: &[Value]) -> Result<()> {
        let start = g.range(g.one(id, "conclusion")?)[1];
        let end = g.range(id)[1];
        let text = g
            .unit
            .source
            .get(start..end)
            .ok_or_else(|| g.error(id, "formula"))?;
        write!(self.html,r#"<section class="part" id="proof-{label}" tabindex="-1"><h4>Proof</h4><div class="proof">{}</div>"#,escape(text.trim())).unwrap();
        if !formulas.is_empty() {
            self.html
                .push_str(r#"<div class="terms"><h4>Proof expressions</h4><ol>"#);
            for row in formulas {
                write!(
                    self.html,
                    "<li><span class=\"muted\">{}</span> &nbsp; ",
                    escape(field(row, "role"))
                )
                .unwrap();
                self.formula(g, row)?;
                self.html.push_str("</li>");
            }
            self.html.push_str("</ol></div>");
        }
        self.html.push_str("</section>");
        Ok(())
    }

    fn links(&mut self, id: &str) -> Result<()> {
        let Some(network) = self.network else {
            return Ok(());
        };
        let node = &network[id];
        let invalid = || problem("evidence", "unknown dependency");
        if let Some(holes) = node["holes"].as_array().filter(|a| !a.is_empty()) {
            self.html
                .push_str(r#"<section class="goals"><h4>Open goals</h4><ul>"#);
            for hole in holes {
                let name = escape(hole["name"].as_str().ok_or_else(invalid)?);
                let goal = escape(hole["display"].as_str().ok_or_else(invalid)?);
                write!(
                    self.html,
                    r#"<li><code>{name}</code> &nbsp; <code>{goal}</code></li>"#
                )
                .unwrap();
                self.bound()?;
            }
            self.html.push_str("</ul></section>");
        }
        if node["external"] == false && node["form"] != "axiom" && node["state"] != "conditional" {
            if let Some(premises) = node["axioms"].as_array().filter(|a| !a.is_empty()) {
                self.html.push_str(r#"<p class="note">Assumptions"#);
                for premise in premises {
                    let text = escape(premise.as_str().unwrap_or("Private imported assumption"));
                    write!(self.html, " <code>{text}</code>").unwrap();
                    self.bound()?;
                }
                self.html.push_str("</p>");
            }
        }
        for (key, title) in [("uses", "Uses"), ("usedBy", "Used by")] {
            let Some(names) = node[key].as_array().filter(|a| !a.is_empty()) else {
                continue;
            };
            write!(
                self.html,
                r#"<div class="edges" data-direction="{key}"><strong>{title}</strong><ul>"#
            )
            .unwrap();
            for name in names {
                let name = name.as_str().ok_or_else(invalid)?;
                let linked = network.get(name).ok_or_else(invalid)?;
                write!(self.html, r##"<li><a href="#{}"><code>{}</code></a> <span class="muted">({})</span></li>"##,
                    field(linked, "label"), escape(name), escape(field(linked, "state"))).unwrap();
                self.bound()?;
            }
            self.html.push_str("</ul></div>");
        }
        Ok(())
    }

    fn imports(&mut self) -> Result<()> {
        let Some(network) = self.network else {
            return Ok(());
        };
        let mut heading = false;
        for (name, node) in network.iter().filter(|(_, node)| node["external"] == true) {
            if !heading {
                self.html.push_str("<h2>Imported declarations</h2>");
                heading = true;
            }
            write!(self.html, r#"<section class="claim" id="{}" tabindex="-1"><h3><code>{}</code></h3><p>Imported {} ({})</p>"#,
                field(node,"label"),escape(name),escape(field(node,"form")),escape(field(node,"state"))).unwrap();
            self.links(name)?;
            self.html.push_str("</section>");
            self.bound()?;
        }
        Ok(())
    }

    fn claim(
        &mut self,
        g: &Graph<'_>,
        item: &Value,
        claim: &Value,
        formulas: &[Value],
        citations: bool,
    ) -> Result<()> {
        let id = field(item, "id");
        let form = field(item, "form");
        let label = field(item, "label");
        let number = &label[1..];
        let key = escape(field(item, "claim"));
        let (title, _, status) = render::heading(g, id, claim)?;
        let state = field(claim, "state");
        let definition = form == "definition";
        let proof = !g.targets(id, "step").is_empty();
        write!(self.html,r#"<div class="heading"><h3><span class="label">{title} {number}</span> <code>{key}</code></h3><span class="state" data-state="{state}">{status}</span></div>
<nav class="jump" aria-label="Go to parts of {key}">"#).unwrap();
        if !definition {
            write!(self.html, r##"<a href="#hyp-{label}">Hypotheses</a>"##).unwrap();
        }
        if proof {
            write!(self.html, r##"<a href="#proof-{label}">Proof</a>"##).unwrap();
        }
        if citations {
            self.html
                .push_str(r##"<a href="#bibliography">Citations</a>"##);
        }
        write!(self.html, r##"<a href="#src-{label}">Source</a></nav>"##).unwrap();
        if state == "conditional" {
            let names = claim["axioms"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| escape(s.as_str().unwrap()))
                .collect::<Vec<_>>();
            write!(
                self.html,
                "<p>Subject to <code>{}</code>.</p>",
                names.join(", ")
            )
            .unwrap();
        }
        let role = if definition { "body" } else { "conclusion" };
        let focus = formulas
            .iter()
            .position(|r| r["role"] == role && r["owner"] == id)
            .ok_or_else(|| g.error(id, "formula"))?;
        if !definition {
            self.hypotheses(g, id, label, &formulas[..focus])?;
        }
        self.html.push_str(r#"<div class="formula">"#);
        if definition {
            let [a, b] = g.range(id);
            let [lo, hi] = range(&formulas[focus], "source");
            let prefix = g
                .unit
                .source
                .get(a..lo)
                .ok_or_else(|| g.error(id, "formula"))?;
            let suffix = g
                .unit
                .source
                .get(hi..b)
                .ok_or_else(|| g.error(id, "formula"))?;
            write!(self.html, "<code>{}</code>", escape(prefix)).unwrap();
            self.formula(g, &formulas[focus])?;
            write!(self.html, "<code>{}</code>", escape(suffix.trim_end())).unwrap();
        } else {
            self.formula(g, &formulas[focus])?;
        }
        self.html.push_str("</div>");
        self.links(field(item, "claim"))?;
        if proof {
            self.proof(g, id, label, &formulas[focus + 1..])?;
        }
        Ok(())
    }

    fn item(
        &mut self,
        g: &Graph<'_>,
        item: &Value,
        index: &Index,
        claims: &BTreeMap<String, Value>,
        formulas: &[Value],
    ) -> Result<()> {
        let start = self.html.len();
        let n = self.items.len();
        let label = anchor(item, n);
        let form = field(item, "form");
        let value = escape(field(item, "value"));
        let id = field(item, "id");
        if item["unit"] != g.unit.name
            || item["revision"] != g.unit.link["revision"]
            || range(item, "source") != g.range(id)
        {
            return Err(g.error(id, "evidence"));
        }
        let class = if display(item) { "claim" } else { "item" };
        write!(
            self.html,
            r#"<div class="{class}" id="{label}" tabindex="-1" data-item="{n}" data-form="{form}">"#
        )
        .unwrap();
        let count = self.formulas.len();
        match form {
            "title" => write!(self.html, "<h1>{value}</h1>").unwrap(),
            "author" => write!(self.html, r#"<p class="author">{value}</p>"#).unwrap(),
            "abstract" => write!(self.html, r#"<p class="abstract">{value}</p>"#).unwrap(),
            "section" => write!(self.html, "<h2>{value}</h2>").unwrap(),
            "subsection" => write!(self.html, "<h3>{value}</h3>").unwrap(),
            "prose" => write!(self.html, r#"<p class="prose">{value}</p>"#).unwrap(),
            "reference" => write!(
                self.html,
                r##"<p class="link">See <a data-reference="{n}" href="#{}">{}</a>.</p>"##,
                field(item, "label"),
                escape(field(item, "target"))
            )
            .unwrap(),
            "cite" => write!(
                self.html,
                r##"<p class="link">See <a data-citation="{n}" href="#B{}">{value}</a>.</p>"##,
                item["entry"]
            )
            .unwrap(),
            "bibliography" => {
                let book = index
                    .bibliography
                    .as_ref()
                    .ok_or_else(|| g.error(id, "unresolved"))?;
                self.html.push_str("<h2>Bibliography</h2><ol>");
                for (i, (key, text)) in book.entries.iter().enumerate() {
                    write!(
                        self.html,
                        r#"<li id="B{i}" tabindex="-1"><strong>{}</strong> · {}</li>"#,
                        escape(key),
                        escape(text)
                    )
                    .unwrap();
                    self.bound()?;
                }
                self.html.push_str("</ol>");
            }
            "equation" => {
                let [formula] = formulas else {
                    return Err(g.error(id, "formula"));
                };
                write!(self.html,r##"<div class="heading"><h3><span class="label">Display {}</span> <code>{value}</code></h3>
<a href="#src-{label}">Source</a></div><div class="formula">"##,&label[1..]).unwrap();
                self.formula(g, formula)?;
                self.html.push_str("</div>");
            }
            _ => {
                let claim = &claims[field(item, "claim")];
                self.claim(g, item, claim, formulas, index.bibliography.is_some())?;
            }
        }
        if self.formulas.len() - count != formulas.len() {
            return Err(g.error(id, "formula"));
        }
        self.html.push_str("</div>\n");
        self.items.push([start, self.html.len()]);
        self.bound()
    }

    fn source(&mut self, g: &Graph<'_>, item: &Value, n: usize) -> Result<()> {
        let label = field(item, "label");
        let [lo, hi] = range(item, "source");
        let source = g
            .unit
            .source
            .get(lo..hi)
            .ok_or_else(|| g.error(field(item, "id"), "evidence"))?;
        let name = escape(field(item, "value"));
        let path = escape(&g.unit.path);
        let revision = field(item, "revision");
        write!(self.html,r#"<section class="source" id="src-{label}" tabindex="-1" data-revision="{revision}" data-start="{lo}" data-end="{hi}">
<h3>{name}</h3><p class="muted"><code>{path}</code> · UTF-8 bytes {lo}–{hi}</p><pre><code>"#).unwrap();
        let start = self.html.len();
        self.html.push_str(&escape(source));
        self.sources
            .push(json!({"item":n,"path":g.unit.path,"generated":[start,self.html.len()]}));
        writeln!(
            self.html,
            r##"</code></pre><a href="#{label}">Return to {name}</a></section>"##
        )
        .unwrap();
        self.bound()
    }
}

pub(super) fn attach(
    graphs: &[Graph<'_>],
    index: &Index,
    claims: &BTreeMap<String, Value>,
    receipt: &Value,
    network: Option<&super::preview::Network>,
    paper: &mut Value,
) -> Result<()> {
    let items = paper["items"].as_array().unwrap();
    let formulas = paper["formulas"].as_array().unwrap();
    let mut page = Page {
        network,
        ..Page::default()
    };
    let by_name: BTreeMap<_, _> = graphs.iter().map(|g| (g.unit.name.as_str(), g)).collect();
    page.header(items, field(paper, "state"))?;
    // TeX already records every expression in display order, including
    // repeated proof operands. Partition by generated intervals so an
    // occurrence cannot be dropped or borrowed from an adjacent claim.
    for item in items {
        let graph = by_name[field(item, "unit")];
        let [a, b] = range(item, "generated");
        let start = page.formulas.len();
        let mut end = start;
        while let Some(row) = formulas.get(end) {
            let [lo, hi] = range(row, "generated");
            if lo >= b {
                break;
            }
            if lo < a || hi > b || lo >= hi {
                return Err(graph.error(field(item, "id"), "formula"));
            }
            end += 1;
        }
        page.item(graph, item, index, claims, &formulas[start..end])?;
    }
    if page.formulas.len() != formulas.len() {
        return Err(problem("formula", "incomplete reading view"));
    }
    page.imports()?;
    if items.iter().any(display) {
        page.html
            .push_str(r#"<h2 id="sources" tabindex="-1">Source excerpts</h2>"#);
        for (n, item) in items.iter().enumerate().filter(|(_, i)| display(i)) {
            page.source(by_name[field(item, "unit")], item, n)?;
        }
    }
    writeln!(
        page.html,
        r##"</main></div><footer><a href="#article">Back to manuscript</a>
<p>Snapshot <code>{}</code></p></footer></body></html>"##,
        escape(field(receipt, "snapshot"))
    )
    .unwrap();
    page.bound()?;
    paper["htmlRanges"] =
        json!({"items":page.items, "formulas":page.formulas, "sources":page.sources});
    paper["htmlSha256"] = json!(sha256(page.html.as_bytes()));
    paper["html"] = Value::String(page.html);
    Ok(())
}
