//! One closed migration slice: a single real definition with no global references.

use crate::source::{lex, Kind};
use crate::term::{parse, Expr};
use crate::Error;
use serde::Serialize;
use serde_json::{json, Value};

pub struct Definition {
    name: String,
    parameter: String,
    body: Expr,
    meaning: Term,
}

#[derive(Serialize)]
#[serde(tag = "op", rename_all = "lowercase")]
enum Term {
    Bound {
        r#ref: String,
        r#type: &'static str,
    },
    Number {
        value: String,
        r#type: &'static str,
    },
    #[serde(rename = "+")]
    Add {
        args: Box<[Term; 2]>,
        r#type: &'static str,
    },
    #[serde(rename = "*")]
    Mul {
        args: Box<[Term; 2]>,
        r#type: &'static str,
    },
    #[serde(rename = "^")]
    Pow {
        args: Box<[Term; 2]>,
        r#type: &'static str,
    },
}

fn lower(expr: &Expr, binder: &str, domain: &'static str) -> Option<Term> {
    let child = |e| lower(e, binder, "ℝ");
    Some(match expr {
        Expr::Name { .. } => Term::Bound {
            r#ref: binder.into(),
            r#type: domain,
        },
        Expr::Number { value } => Term::Number {
            value: value.clone(),
            r#type: domain,
        },
        Expr::Add { args } => Term::Add {
            args: Box::new([child(&args[0])?, child(&args[1])?]),
            r#type: domain,
        },
        Expr::Mul { args } => Term::Mul {
            args: Box::new([child(&args[0])?, child(&args[1])?]),
            r#type: domain,
        },
        Expr::Pow { args } => Term::Pow {
            args: Box::new([child(&args[0])?, lower(&args[1], binder, "ℕ")?]),
            r#type: domain,
        },
        Expr::Call { .. } | Expr::Cast { .. } => return None,
    })
}

impl Definition {
    pub fn parse(input: &str) -> Result<Self, Error> {
        let tokens = lex(input)?;
        if let Some(newline) = tokens.iter().find(|t| t.kind == Kind::Newline) {
            return Err(Error::new(newline.start, "expected one definition line"));
        }
        let end = tokens
            .iter()
            .find(|t| t.kind == Kind::Comment)
            .map_or(input.len(), |t| t.start);
        let spans: Vec<_> = tokens
            .iter()
            .filter(|t| !matches!(t.kind, Kind::Space | Kind::Comment))
            .collect();
        let pattern = ["define", "", "(", "", ":", "ℝ", ")", "="];
        for (i, expected) in pattern.iter().enumerate() {
            let token = spans
                .get(i)
                .ok_or_else(|| Error::new(input.len(), "missing header"))?;
            let good = if expected.is_empty() {
                token.kind == Kind::Name
            } else {
                input[token.start..token.end] == **expected
            };
            if !good {
                return Err(Error::new(
                    token.start,
                    "expected define f(x : ℝ) = expression",
                ));
            }
        }
        let value = |i: usize| &input[spans[i].start..spans[i].end];
        let (name, parameter) = (value(1), value(3));
        if name == parameter {
            return Err(Error::new(
                spans[3].start,
                "parameter shadows the definition",
            ));
        }
        let offset = spans[7].end;
        let body = parse(input[offset..end].trim_end())
            .map_err(|e| Error::new(offset + e.offset, e.message))?;
        let names = body.names();
        if names.len() != 1 || !names.contains(parameter) {
            return Err(Error::new(
                offset,
                "expected exactly the declared real parameter",
            ));
        }
        let meaning = lower(&body, &format!("{name}.p1"), "ℝ").ok_or_else(|| {
            Error::new(offset, "calls and casts are outside this definition subset")
        })?;
        Ok(Self {
            name: name.into(),
            parameter: parameter.into(),
            body,
            meaning,
        })
    }

    pub fn declaration(&self) -> Value {
        let id = format!("{}.p1", self.name);
        json!({
            "kind":"definition","id":self.name,"line":1,
            "parameter":{"id":id,"name":self.parameter,"line":1,"type":"ℝ"},
            "body":self.meaning
        })
    }

    /// Generate only from validated identifiers and the expression tree.
    pub fn request(&self) -> Value {
        let (f, x, body) = (&self.name, &self.parameter, &self.body);
        let code = format!("import Mathlib.Data.Real.Basic\n\nnoncomputable def {f} ({x} : ℝ) : ℝ := {body}\n\nexample ({x} : ℝ) : _root_.{f} {x} = {body} := rfl\n");
        json!({"version":1,"id":1,"method":"verify",
               "params":{"code":code,"names":[f],"expand":[f],"budget":512,"search":[]}})
    }
}
