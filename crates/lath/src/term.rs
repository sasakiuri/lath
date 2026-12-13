//! Bounded arithmetic syntax. No proof search or type elaboration happens here.

use crate::source::{lex, Kind, Token};
use crate::Error;
use serde::Serialize;
use std::collections::BTreeSet;
use std::fmt;

// Keep these bounds in sync with lath/terms.py.
const MAX_DEPTH: usize = 64;
const MAX_NODES: usize = 511;
const MAX_CHARS: usize = 4096;
const RESERVED: &[&str] = &[
    "by", "sorry", "admit", "let", "fun", "match", "do", "if", "show", "have",
];

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "op", rename_all = "lowercase")]
pub enum Expr {
    Name {
        value: String,
    },
    Number {
        value: String,
    },
    Call {
        value: String,
        args: Box<[Expr; 1]>,
    },
    Cast {
        args: Box<[Expr; 1]>,
    },
    #[serde(rename = "+")]
    Add {
        args: Box<[Expr; 2]>,
    },
    #[serde(rename = "*")]
    Mul {
        args: Box<[Expr; 2]>,
    },
    #[serde(rename = "^")]
    Pow {
        args: Box<[Expr; 2]>,
    },
}

struct Parser<'a> {
    source: &'a str,
    tokens: std::vec::IntoIter<Token>,
    nodes: usize,
}

impl Parser<'_> {
    fn peek(&self) -> &str {
        self.tokens
            .as_slice()
            .first()
            .map_or("", |t| &self.source[t.start..t.end])
    }

    fn offset(&self) -> usize {
        self.tokens
            .as_slice()
            .first()
            .map_or(self.source.len(), |t| t.start)
    }

    fn eat(&mut self, text: &str) -> bool {
        if self.peek() != text {
            return false;
        }
        self.tokens.next();
        true
    }

    fn expect(&mut self, text: &str) -> Result<(), Error> {
        if self.eat(text) {
            Ok(())
        } else {
            Err(Error::new(self.offset(), format!("expected '{text}'")))
        }
    }

    fn count_node(&mut self, offset: usize) -> Result<(), Error> {
        self.nodes += 1;
        if self.nodes > MAX_NODES {
            return Err(Error::new(offset, "term exceeds the node limit"));
        }
        Ok(())
    }

    fn atom(&mut self, depth: usize, cast_source: bool) -> Result<Expr, Error> {
        let token = self
            .tokens
            .next()
            .ok_or_else(|| Error::new(self.source.len(), "expected an atom"))?;
        let text = &self.source[token.start..token.end];
        if text == "(" {
            if depth >= MAX_DEPTH {
                return Err(Error::new(token.start, "too many nested parentheses"));
            }
            if self.eat("↑") {
                self.count_node(token.start)?;
                let arg = self.atom(depth + 1, true)?;
                self.expect(":")?;
                self.expect("ℝ")?;
                self.expect(")")?;
                return Ok(Expr::Cast {
                    args: Box::new([arg]),
                });
            }
            let inner = self.sum(depth + 1)?;
            if cast_source && self.eat(":") {
                self.expect("ℕ")?;
            }
            self.expect(")")?;
            return Ok(inner);
        }
        self.count_node(token.start)?;
        match token.kind {
            Kind::Name if !RESERVED.contains(&text) => Ok(Expr::Name { value: text.into() }),
            Kind::Number => {
                let digits = text.trim_start_matches('0');
                let value = if digits.is_empty() { "0" } else { digits };
                Ok(Expr::Number {
                    value: value.into(),
                })
            }
            _ => Err(Error::new(
                token.start,
                "expected a variable, number or '('",
            )),
        }
    }

    fn power(&mut self, depth: usize) -> Result<Expr, Error> {
        let mut base = self.atom(depth, false)?;
        let next = self.tokens.as_slice().first().map(|t| t.kind);
        if matches!(next, Some(Kind::Name | Kind::Number)) || self.peek() == "(" {
            if let Expr::Name { value } = base {
                // A call replaces the name node. Only its argument adds nodes.
                base = Expr::Call {
                    value,
                    args: Box::new([self.atom(depth, false)?]),
                };
            }
        }
        if !self.eat("^") {
            return Ok(base);
        }
        let offset = self.offset();
        self.count_node(offset)?;
        let exponent = self.atom(depth, false)?;
        if !matches!(&exponent, Expr::Number { value } if value == "2") {
            return Err(Error::new(offset, "only the exponent 2 is supported"));
        }
        Ok(Expr::Pow {
            args: Box::new([base, exponent]),
        })
    }

    fn product(&mut self, depth: usize) -> Result<Expr, Error> {
        let mut left = self.power(depth)?;
        while matches!(self.peek(), "*" | "×" | "·") {
            self.count_node(self.offset())?;
            self.tokens.next();
            left = Expr::Mul {
                args: Box::new([left, self.power(depth)?]),
            };
        }
        Ok(left)
    }

    fn sum(&mut self, depth: usize) -> Result<Expr, Error> {
        let mut left = self.product(depth)?;
        while self.peek() == "+" {
            self.count_node(self.offset())?;
            self.tokens.next();
            left = Expr::Add {
                args: Box::new([left, self.product(depth)?]),
            };
        }
        Ok(left)
    }
}

impl Expr {
    fn children(&self) -> &[Expr] {
        match self {
            Self::Name { .. } | Self::Number { .. } => &[],
            Self::Call { args, .. } | Self::Cast { args } => args.as_slice(),
            Self::Add { args } | Self::Mul { args } | Self::Pow { args } => args.as_slice(),
        }
    }

    /// Free variable names, excluding function symbols.
    pub fn names(&self) -> BTreeSet<String> {
        fn collect(node: &Expr, names: &mut BTreeSet<String>) {
            if let Expr::Name { value } = node {
                names.insert(value.clone());
            }
            for child in node.children() {
                collect(child, names);
            }
        }
        let mut result = BTreeSet::new();
        collect(self, &mut result);
        result
    }

    fn validate(&self, depth: usize) -> Result<(), Error> {
        if depth > MAX_DEPTH {
            return Err(Error::new(0, "term exceeds the depth limit"));
        }
        if depth > 1 && matches!(self, Self::Cast { .. }) {
            return Err(Error::new(0, "a cast must be the entire endpoint"));
        }
        for child in self.children() {
            child.validate(depth + 1)?;
        }
        Ok(())
    }

    fn precedence(&self) -> u8 {
        match self {
            Self::Add { .. } => 1,
            Self::Mul { .. } => 2,
            Self::Pow { .. } => 3,
            Self::Call { .. } => 4,
            Self::Name { .. } | Self::Number { .. } | Self::Cast { .. } => 5,
        }
    }

    fn write_at(&self, f: &mut fmt::Formatter<'_>, minimum: u8) -> fmt::Result {
        if self.precedence() < minimum {
            write!(f, "({self})")
        } else {
            write!(f, "{self}")
        }
    }
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (op, args) = match self {
            Self::Name { value } | Self::Number { value } => return f.write_str(value),
            Self::Call { value, args } => {
                write!(f, "{value} ")?;
                return args[0].write_at(f, 5);
            }
            Self::Cast { args } => {
                // Keep the source domain explicit when no variable fixes it.
                let operand = &args[0];
                if operand.names().is_empty() {
                    return write!(f, "(↑({operand} : ℕ) : ℝ)");
                }
                f.write_str("(↑")?;
                operand.write_at(f, 5)?;
                return f.write_str(" : ℝ)");
            }
            Self::Add { args } => ("+", args),
            Self::Mul { args } => ("*", args),
            Self::Pow { args } => ("^", args),
        };
        let prec = self.precedence();
        // Preserve right grouping and distinguish (x ^ 2) ^ 2 from x ^ 2 ^ 2.
        args[0].write_at(f, prec + u8::from(op == "^"))?;
        write!(f, " {op} ")?;
        args[1].write_at(f, prec + 1)
    }
}

/// Parse exactly one term. Only horizontal spaces and tabs may be discarded.
pub fn parse(input: &str) -> Result<Expr, Error> {
    if let Some((offset, _)) = input.char_indices().nth(MAX_CHARS) {
        return Err(Error::new(offset, "term too long"));
    }
    let mut tokens = lex(input)?;
    tokens.retain(|token| token.kind != Kind::Space);
    let mut parser = Parser {
        source: input,
        tokens: tokens.into_iter(),
        nodes: 0,
    };
    let tree = parser.sum(0)?;
    if !parser.peek().is_empty() {
        return Err(Error::new(parser.offset(), "unexpected token"));
    }
    tree.validate(1)?;
    if tree.to_string().chars().count() > MAX_CHARS {
        return Err(Error::new(0, "canonical term too long"));
    }
    Ok(tree)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn canonical_grouping_and_free_variables() {
        for (input, expected) in [
            ("x+y+000", "x + y + 0"),
            ("x + (y+001)", "x + (y + 1)"),
            ("x×y·z", "x * y * z"),
            ("x*(y*z)", "x * (y * z)"),
            ("(x+1)*(x+y)^2", "(x + 1) * (x + y) ^ 2"),
            ("(x^2)^02", "(x ^ 2) ^ 2"),
            ("f (g(x+2))^2", "f (g (x + 2)) ^ 2"),
            ("(↑(n+1 : ℕ):ℝ)", "(↑(n + 1) : ℝ)"),
            ("(↑0:ℝ)", "(↑(0 : ℕ) : ℝ)"),
        ] {
            let ast = parse(input).unwrap();
            assert_eq!(ast.to_string(), expected);
            assert_eq!(parse(expected).unwrap(), ast);
        }
        assert_eq!(
            parse("f (y + x) + y").unwrap().names(),
            BTreeSet::from(["x".into(), "y".into()])
        );
    }

    #[test]
    fn structural_json() {
        let ast = parse("(↑(f x + 02) : ℝ)").unwrap();
        assert_eq!(
            serde_json::to_value(ast).unwrap(),
            json!({"op":"cast","args":[{"op":"+","args":[
                {"op":"call","value":"f","args":[{"op":"name","value":"x"}]},
                {"op":"number","value":"2"}
            ]}]})
        );
    }

    #[test]
    fn rejects_unconsumed_text_and_invalid_casts() {
        for input in [
            "",
            "(",
            "x)",
            "x+",
            "a^3",
            "x^2^2",
            "f x y",
            "by sorry",
            "x -- comment",
            "x\n",
            "x := 1",
            "↑n",
            "(↑n + 1 : ℝ)",
            "(↑n : ℕ)",
            "(↑(↑n:ℝ):ℝ)",
            "x + (↑n:ℝ)",
        ] {
            assert!(parse(input).is_err(), "{input}");
        }
        assert_eq!(parse("a× )").unwrap_err().offset, "a× ".len());
    }

    #[test]
    fn limits_apply_to_input_tree_and_rendered_form() {
        assert!(parse(&"x".repeat(MAX_CHARS)).is_ok());
        assert!(parse(&"x".repeat(MAX_CHARS + 1)).is_err());
        assert!(parse(&format!("{}+1", "x".repeat(MAX_CHARS - 2))).is_err());
        assert!(parse(&format!("{}x", "x+".repeat(MAX_DEPTH - 1))).is_ok());
        assert!(parse(&format!("{}x", "x+".repeat(MAX_DEPTH))).is_err());
        assert!(parse(&"(".repeat(1000)).is_err());
        let mut balanced = "x".to_owned();
        for _ in 0..8 {
            balanced = format!("({balanced}+{balanced})");
        }
        assert!(parse(&balanced).is_ok()); // 511 nodes
        assert!(parse(&format!("{balanced}+x")).is_err());
    }

    #[test]
    fn seeded_utf8_token_and_parser_properties() {
        // Mix valid syntax, incomplete edits and unrelated unicode, reproducibly.
        let pieces = [
            "x", "1", "f ", "(", ")", "+", "^2", "·", "↑", "ℝ", ":", "--", "\t", "\r\n", "🦀", "?",
            " ",
        ];
        let mut seed = 0x69f0_b2c4_u32;
        let mut next = || {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed >> 8) as usize
        };
        // Random characters mostly yield invalid inputs. Also exercise the
        // reconstruction invariant on terms generated from the grammar.
        for _ in 0..512 {
            let mut term = "f (x + 1)".to_owned();
            for _ in 0..(next() % 12) {
                term = match next() % 5 {
                    0 => format!("({term})^2"),
                    1 => format!("({term}) × n"),
                    2 => format!("y + ({term})"),
                    3 => format!("f ({term})"),
                    _ => format!("{term} + 002"),
                };
            }
            let tree = parse(&term).unwrap();
            assert_eq!(parse(&tree.to_string()).unwrap(), tree);
        }
        for _ in 0..2048 {
            let mut input = String::new();
            for _ in 0..(next() % 48) {
                input.push_str(pieces[next() % pieces.len()]);
            }
            let mut end = 0;
            for token in lex(&input).unwrap() {
                assert_eq!(token.start, end);
                assert!(token.end > token.start && input.is_char_boundary(token.end));
                end = token.end;
            }
            assert_eq!(end, input.len());
            match parse(&input) {
                Ok(tree) => assert_eq!(parse(&tree.to_string()).unwrap(), tree),
                Err(err) => assert!(input.is_char_boundary(err.offset)),
            }
        }
    }
}
