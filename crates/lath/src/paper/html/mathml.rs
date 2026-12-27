//! Serialize the resolved expression visited by the TeX renderer. Native
//! MathML retains the operand tree, including explicit casts and domains.
use super::{escape, field, Graph, Result};

fn typ(name: &str) -> String {
    let parts = name
        .split(" → ")
        .map(|s| format!("<mi>{}</mi>", escape(s)))
        .collect::<Vec<_>>();
    format!("<mrow>{}</mrow>", parts.join("<mo>→</mo>"))
}

fn group(inner: String) -> String {
    format!("<mrow><mo>(</mo>{inner}<mo>)</mo></mrow>")
}

pub(super) fn expression(g: &Graph<'_>, id: &str, depth: usize) -> Result<String> {
    if depth > 128 {
        return Err(g.error(id, "limit"));
    }
    let node = g.nodes[id];
    let op = field(node, "op");
    let t = field(node, "type");
    let sub = |key: &str| expression(g, key, depth + 1);
    let ascribed = |s: String| group(format!("{s}<mo>:</mo>{}", typ(t)));
    let rendered = match (op, g.targets(id, "operand")) {
        ("number", []) => format!("<mn>{}</mn>", escape(field(node, "value"))),
        ("reference", []) => format!("<mi>{}</mi>", escape(field(node, "value"))),
        ("⊥", []) => "<mo>⊥</mo>".to_owned(),
        ("∀" | "∃", [body]) => {
            let binder = g.nodes[g.one(id, "binds")?];
            let name = escape(field(binder, "name"));
            let domain = typ(field(binder, "type"));
            group(format!(
                "<mo>{op}</mo><mi>{name}</mi><mo>∈</mo>{domain}<mo>,</mo>{}",
                sub(body)?
            ))
        }
        ("annotate", [a]) => ascribed(sub(a)?),
        ("↑" | "↑ℤ" | "↑ℚ", [a]) => ascribed(format!("<mo>↑</mo>{}", sub(a)?)),
        ("/", [a, b]) => ascribed(format!("<mfrac>{}{}</mfrac>", sub(a)?, sub(b)?)),
        ("neg", [a]) => ascribed(format!("<mo>−</mo>{}", sub(a)?)),
        ("-", [a, b]) if matches!(t, "ℕ" | "ℤ" | "ℚ") => {
            ascribed(format!("{}<mo>−</mo>{}", sub(a)?, sub(b)?))
        }
        ("¬", [a]) => group(format!("<mo>¬</mo>{}", sub(a)?)),
        ("^ 2", [a]) => group(format!("<msup>{}<mn>2</mn></msup>", sub(a)?)),
        ("apply", [f, a]) => format!(
            "<mrow>{}<mo>&#x2061;</mo>{}</mrow>",
            sub(f)?,
            group(sub(a)?)
        ),
        (_, [a, b]) => {
            let symbol = match op {
                "*" => "·",
                "-" => "−",
                _ => op,
            };
            group(format!("{}<mo>{}</mo>{}", sub(a)?, escape(symbol), sub(b)?))
        }
        _ => return Err(g.error(id, "formula")),
    };
    Ok(rendered)
}
