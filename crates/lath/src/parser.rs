//! The versioned manuscript grammar, compiled once from the bundled specification.
//! Parsing is independent of project settings. An accepted tree is never a proof.

use crate::source::{self, Kind, Token};
use crate::Error;
use serde::Serialize;
use std::collections::{BTreeMap, HashMap};
use std::sync::LazyLock;

#[derive(Debug, Serialize)]
pub struct Leaf<'s> {
    #[serde(flatten)]
    pub token: Token,
    pub text: &'s str,
}

#[derive(Debug, Serialize, Default)]
pub struct Syntax {
    pub kind: &'static str,
    pub span: [usize; 2],
    pub children: Vec<usize>,
}

#[derive(Debug, Serialize, Default)]
pub struct Ast {
    pub kind: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<String>,
    pub origin: usize,
    pub children: Vec<usize>,
}

#[derive(Debug, Serialize)]
pub struct Diagnostic {
    pub code: &'static str,
    pub span: [usize; 2],
}

#[derive(Debug, Serialize)]
pub struct Tree<'s> {
    pub version: u8,
    pub verified: bool,
    pub complete: bool,
    pub tokens: Vec<Leaf<'s>>,
    pub syntax: Vec<Syntax>,
    pub ast: Vec<Ast>,
    pub diagnostics: Vec<Diagnostic>,
}

const CONTROL: &[&str] = &[
    "admit", "auto", "by", "do", "exact", "fun", "have", "if", "Lean", "let", "match", "show",
    "sorry",
];

// METHOD is a lexical terminal. Only exact, complete phrases take priority
// over references. The public fixtures cross-check this list against S01.
const METHODS: [&str; 45] = [
    "reflexivity",
    "symmetry",
    "transitivity",
    "congruence",
    "weakening a strict inequality",
    "weakening equality to an inequality",
    "algebraic normalization",
    "commutativity of addition",
    "commutativity of multiplication",
    "associativity of addition",
    "associativity of multiplication",
    "exchanging the first two summands",
    "exchanging the last two summands",
    "exchanging the first two factors",
    "exchanging the last two factors",
    "doubling",
    "definition of a square",
    "left distributivity",
    "right distributivity",
    "additive identity",
    "multiplicative identity",
    "multiplication by zero",
    "positivity of one",
    "nonnegativity of one",
    "adding one",
    "adding a positive quantity",
    "adding a nonnegative quantity",
    "monotonicity of addition",
    "strict monotonicity of addition",
    "multiplication by a nonnegative quantity",
    "multiplication by a positive quantity",
    "multiplication by a nonpositive quantity",
    "multiplication by a negative quantity",
    "multiplication of inequalities",
    "positivity of a sum",
    "nonnegativity of a sum",
    "positivity of a product",
    "nonnegativity of a product",
    "nonnegativity of squares",
    "nonnegativity of natural numbers",
    "monotonicity of the successor",
    "order preservation under the natural embedding",
    "order reflection under the natural embedding",
    "equality preservation under the natural embedding",
    "injectivity of the natural embedding",
];

struct Part {
    symbol: String,
    required: bool,
    repeat: bool,
}

type Grammar = BTreeMap<String, Vec<Vec<Part>>>;

static RULES: LazyLock<Grammar> = LazyLock::new(|| {
    #[derive(serde::Deserialize)]
    struct Specification {
        version: u8,
        grammar: BTreeMap<String, String>,
    }
    let spec: Specification =
        toml::from_str(include_str!("../../../docs/specification/grammar.toml"))
            .expect("bundled manuscript grammar must be valid");
    assert_eq!(spec.version, 1);
    spec.grammar
        .into_iter()
        .map(|(name, body)| {
            let choices = body
                .split(" | ")
                .map(|seq| {
                    seq.split_ascii_whitespace()
                        .map(|part| Part {
                            symbol: part.trim_end_matches(['?', '*', '+']).to_owned(),
                            required: !part.ends_with(['?', '*']),
                            repeat: part.ends_with(['*', '+']),
                        })
                        .collect()
                })
                .collect();
            (name, choices)
        })
        .collect()
});

fn significant(tokens: &[Leaf], end: usize) -> Vec<Token> {
    let mut stream = Vec::new();
    let mut content = false;
    for leaf in tokens {
        match leaf.token.kind {
            Kind::Comment | Kind::Space => continue,
            Kind::Newline if !content => continue,
            kind => content = kind != Kind::Newline,
        }
        stream.push(leaf.token);
    }
    if content {
        stream.push(Token {
            kind: Kind::Newline,
            start: end,
            end,
        });
    }
    stream
}

pub(crate) fn token_kind(token: Token, text: &str) -> &'static str {
    match token.kind {
        Kind::Name if !CONTROL.contains(&text) => "NAME",
        Kind::Number => "NUM",
        Kind::Hole => "HOLE",
        Kind::Text => "TEXT",
        Kind::Newline => "NL",
        Kind::Unknown => "invalid",
        _ => "literal",
    }
}

/// Module paths must use the same identifiers as source-level references.
pub(crate) fn is_name(text: &str) -> bool {
    matches!(source::scan(text).as_slice(), [token] if token_kind(*token,text) == "NAME")
}

// A match holds the node ID and the first unconsumed significant token.
// Failure is cached too. No backtracking can alter a successful local choice.
type Match = Option<(usize, usize)>;

struct Frame {
    rule: &'static str,
    start: usize,
    position: usize,
    alternative: usize,
    step: usize,
    repeated: bool,
    children: Vec<usize>,
}

impl Frame {
    fn new(rule: &'static str, start: usize) -> Self {
        Self {
            rule,
            start,
            position: start,
            alternative: 0,
            step: 0,
            repeated: false,
            children: Vec::new(),
        }
    }
}

struct Parser<'s> {
    source: &'s str,
    input: Vec<Token>,
    nodes: Vec<Syntax>,
    memo: HashMap<(&'static str, usize), Match>,
    furthest: usize,
}

impl Parser<'_> {
    fn add(&mut self, kind: &'static str, span: [usize; 2], children: Vec<usize>) -> usize {
        let id = self.nodes.len();
        self.nodes.push(Syntax {
            kind,
            span,
            children,
        });
        id
    }

    fn text(&self, token: Token) -> &str {
        &self.source[token.start..token.end]
    }

    fn leaf(&mut self, pos: usize) -> usize {
        let token = self.input[pos];
        self.add(
            token_kind(token, self.text(token)),
            [token.start, token.end],
            vec![],
        )
    }

    fn terminal(&mut self, symbol: &str, pos: usize) -> Match {
        let token = *self.input.get(pos)?;
        if symbol == "METHOD" {
            let mut end = pos;
            let mut phrase = String::new();
            while let Some(&word) = self.input.get(end) {
                if word.kind == Kind::Newline {
                    break;
                }
                if !phrase.is_empty() {
                    phrase.push(' ');
                }
                phrase.push_str(self.text(word));
                end += 1;
            }
            if !METHODS.contains(&phrase.as_str()) {
                return None;
            }
            let children = (pos..end).map(|i| self.leaf(i)).collect();
            let span = [token.start, self.input[end - 1].end];
            return Some((self.add("METHOD", span, children), end));
        }
        let text = self.text(token);
        if symbol == token_kind(token, text)
            || symbol.strip_prefix('"').and_then(|s| s.strip_suffix('"')) == Some(text)
        {
            return Some((self.leaf(pos), pos + 1));
        }
        None
    }

    /// Evaluate the ordered grammar on a heap stack. Even deep malformed
    /// parentheses and nested proof blocks never consume the Rust call stack.
    fn recognize(&mut self, rule: &'static str, start: usize) -> Match {
        if let Some(hit) = self.memo.get(&(rule, start)) {
            return *hit;
        }
        let mut stack = vec![Frame::new(rule, start)];
        while let Some(frame) = stack.last_mut() {
            let choices = &RULES[frame.rule];
            let key = (frame.rule, frame.start);
            let Some(sequence) = choices.get(frame.alternative) else {
                self.memo.insert(key, None);
                stack.pop();
                continue;
            };
            let pos = frame.position;
            self.furthest = self.furthest.max(pos);
            let Some(part) = sequence.get(frame.step) else {
                let span = [self.input[frame.start].start, self.input[pos - 1].end];
                let node = self.add(frame.rule, span, std::mem::take(&mut frame.children));
                self.memo.insert(key, Some((node, pos)));
                stack.pop();
                continue;
            };
            let symbol = part.symbol.as_str();
            let result = if let Some(previous) = self.memo.get(&(symbol, pos)) {
                *previous
            } else if RULES.contains_key(symbol) {
                stack.push(Frame::new(symbol, pos));
                continue;
            } else {
                self.terminal(symbol, pos)
            };
            if let Some((child, after)) = result {
                frame.position = after;
                frame.children.push(child);
                if part.repeat {
                    frame.repeated = true;
                    continue;
                }
            } else if part.required && !frame.repeated {
                frame.position = frame.start;
                frame.alternative += 1;
                frame.step = 0;
                frame.children.clear();
                continue;
            }
            frame.step += 1;
            frame.repeated = false;
        }
        self.memo[&(rule, start)]
    }

    // Recover only at physical line boundaries. Preserve each failed line,
    // never insert a missing proof or consume a later item as a repair.
    fn recover(&mut self, diagnostics: &mut Vec<Diagnostic>) -> usize {
        let mut children = Vec::new();
        let mut pos = 0;
        let mut header = true;
        while pos < self.input.len() {
            let matched = if pos == 0 {
                self.recognize("module", pos)
            } else {
                None
            }
            .or_else(|| {
                if header {
                    self.recognize("dependency", pos)
                } else {
                    None
                }
            });
            if let Some((node, next)) = matched {
                children.push(node);
                pos = next;
                continue;
            }
            header = false;
            if let Some((node, next)) = self.recognize("item", pos) {
                children.push(node);
                pos = next;
                continue;
            }
            let start = self.input[pos].start;
            while pos < self.input.len() {
                pos += 1;
                if self.input[pos - 1].kind == Kind::Newline {
                    break;
                }
            }
            let span = [start, self.input[pos - 1].end];
            children.push(self.add("invalid", span, vec![]));
            diagnostics.push(Diagnostic {
                code: "syntax.invalid",
                span,
            });
        }
        if diagnostics.is_empty() {
            diagnostics.push(Diagnostic {
                code: "syntax.invalid",
                span: [self.source.len(); 2],
            });
        }
        self.add("document", [0, self.source.len()], children)
    }
}

/// A speculative match may allocate a later child before its siblings.
/// Traverse in reverse source order and reverse once for stable postorder.
fn compact<T: Default>(
    mut nodes: Vec<T>,
    root: usize,
    children: impl Fn(&mut T) -> &mut [usize],
) -> Vec<T> {
    let mut pending = vec![root];
    let mut order = Vec::new();
    while let Some(id) = pending.pop() {
        pending.extend_from_slice(children(&mut nodes[id]));
        order.push(id);
    }
    let mut remap = vec![0; nodes.len()];
    let mut result = Vec::with_capacity(order.len());
    for id in order.into_iter().rev() {
        let mut node = std::mem::take(&mut nodes[id]);
        for child in children(&mut node) {
            *child = remap[*child];
        }
        remap[id] = result.len();
        result.push(node);
    }
    result
}

pub fn parse<'s>(source: &'s str, production: &str) -> Result<Tree<'s>, Error> {
    let (name, _) = RULES
        .get_key_value(production)
        .ok_or_else(|| Error::new(0, "unknown manuscript production"))?;
    let tokens: Vec<_> = source::scan(source)
        .into_iter()
        .map(|token| Leaf {
            token,
            text: &source[token.start..token.end],
        })
        .collect();
    let mut parser = Parser {
        source,
        input: significant(&tokens, source.len()),
        nodes: Vec::new(),
        memo: HashMap::new(),
        furthest: 0,
    };
    let mut diagnostics = Vec::new();
    let root = match parser.recognize(name, 0) {
        Some((id, end))
            if end == parser.input.len()
                || (end + 1 == parser.input.len() && parser.input[end].start == source.len()) =>
        {
            id
        }
        _ if name == "document" => parser.recover(&mut diagnostics),
        _ => {
            let span = parser
                .input
                .get(parser.furthest)
                .map_or([source.len(); 2], |token| [token.start, token.end]);
            diagnostics.push(Diagnostic {
                code: "syntax.invalid",
                span,
            });
            parser.add("invalid", [0, source.len()], vec![])
        }
    };
    let syntax = compact(parser.nodes, root, |n| &mut n.children);
    let ast = abstract_tree(source, &syntax);
    Ok(Tree {
        version: 1,
        verified: false,
        complete: diagnostics.is_empty(),
        tokens,
        syntax,
        ast,
        diagnostics,
    })
}

fn canonical(op: &str) -> &str {
    match op {
        "<=" => "≤",
        "×" | "·" => "*",
        _ => op,
    }
}

// Build the abstract tree bottom up. Retain a concrete origin even on
// intermediate binary operators. Scope and type judgments belong to lowering.
fn abstract_tree(source: &str, syntax: &[Syntax]) -> Vec<Ast> {
    let mut nodes = Vec::new();
    let mut ids: Vec<usize> = Vec::with_capacity(syntax.len());
    let text = |id: usize| {
        let [start, end] = syntax[id].span;
        &source[start..end]
    };
    for (origin, part) in syntax.iter().enumerate() {
        let c = &part.children;
        let child = |i: usize| ids[c[i]];
        let word = |i: usize| text(c[i]);
        let here = text(origin);
        let values = || {
            c.iter()
                .filter_map(|&i| {
                    if syntax[i].kind == "NL"
                        || (syntax[i].kind == "literal"
                            && matches!(text(i), "," | ":" | "(" | ")" | "{" | "}" | "|"))
                    {
                        None
                    } else {
                        Some(ids[i])
                    }
                })
                .collect::<Vec<_>>()
        };
        let mut emit = |kind: &str, value: Option<String>, children: Vec<usize>, at: usize| {
            let id = nodes.len();
            nodes.push(Ast {
                kind: kind.to_owned(),
                value,
                origin: at,
                children,
            });
            id
        };
        let id = match part.kind {
            "invalid" => emit("invalid", None, vec![], origin),
            "NAME" => emit("name", Some(here.into()), vec![], origin),
            "NUM" => emit("number", Some(here.into()), vec![], origin),
            "HOLE" => emit("hole", Some(here[1..].into()), vec![], origin),
            "TEXT" => emit("text", serde_json::from_str(here).ok(), vec![], origin),
            "literal" => emit("symbol", Some(canonical(here).into()), vec![], origin),
            "reference" | "qualified" => emit(
                part.kind,
                Some(here.split_ascii_whitespace().collect()),
                vec![],
                origin,
            ),
            "METHOD" => emit(
                "method",
                Some(here.split_ascii_whitespace().collect::<Vec<_>>().join(" ")),
                vec![],
                origin,
            ),
            "domain" | "visibility" | "side" | "section" | "connector" | "proved" | "binary"
            | "projection" | "quantifier" => emit(
                part.kind,
                Some(here.split_ascii_whitespace().collect::<Vec<_>>().join(" ")),
                vec![],
                origin,
            ),
            "formula" | "implication" | "disjunction" | "conjunction" | "term" | "intersection"
            | "sum" | "product" => {
                let mut left = child(0);
                for &tail in &c[1..] {
                    let args = &syntax[tail].children;
                    let at = if tail == c[c.len() - 1] { origin } else { tail };
                    left = emit(canonical(text(args[0])), None, vec![left, ids[args[1]]], at);
                }
                left
            }
            "quantified" => emit(word(0), None, vec![child(1), child(3), child(5)], origin),
            "comparison" => emit(canonical(word(1)), None, vec![child(0), child(2)], origin),
            "proposition" if word(0) == "¬" => emit("¬", None, vec![child(1)], origin),
            "proposition" if word(0) == "⊥" => emit("⊥", None, vec![], origin),
            "expression" | "proposition" if c.len() == 2 => {
                emit("apply", None, vec![child(0), child(1)], origin)
            }
            "power" if c.len() == 2 && word(0) == "-" => emit("neg", None, vec![child(1)], origin),
            "power" if c.len() == 2 => emit("^ 2", None, vec![child(0)], origin),
            "maximum" => {
                let (left, right) = if c.len() == 3 { (1, 2) } else { (2, 4) };
                emit("max", None, vec![child(left), child(right)], origin)
            }
            "absolute" => emit("abs", None, vec![child(1)], origin),
            "atom" if c.len() == 5 => emit("annotate", None, vec![child(1), child(3)], origin),
            "cast" if word(4) == "ℚ" => emit("↑ℚ", None, vec![child(2)], origin),
            "cast" if word(4) == "ℤ" => emit("↑ℤ", None, vec![child(2)], origin),
            "cast" => emit("↑", None, vec![child(2)], origin),
            "composition" => {
                let operand = |i| {
                    if i == 1 {
                        child(i)
                    } else {
                        ids[syntax[c[i]].children[1]]
                    }
                };
                let mut right = operand(c.len() - 2);
                for i in (1..c.len() - 2).rev() {
                    right = emit(
                        "∘",
                        None,
                        vec![operand(i), right],
                        if i == 1 { origin } else { c[i] },
                    );
                }
                right
            }
            "expression" | "proposition" | "atom" | "argument" | "power" => {
                child(usize::from(word(0) == "("))
            }
            "link" if word(0) == "reference" => {
                emit("paperReference", None, vec![child(1)], origin)
            }
            "module" | "dependency" | "heading" | "link" | "premise" => emit(
                word(0),
                None,
                c[1..c.len() - 1]
                    .iter()
                    .filter(|&&i| text(i) != ":")
                    .map(|&i| ids[i])
                    .collect(),
                origin,
            ),
            "display" => emit("equation", None, vec![child(1), child(3)], origin),
            "claim" => emit(word(0), None, vec![child(1), child(4)], origin),
            "assertion" => emit(word(0), None, vec![child(1)], origin),
            "definition" => emit("define", None, vec![child(1), child(2)], origin),
            "body" if c.len() == 9 => emit("set", None, vec![child(2), child(5), child(7)], origin),
            "body" if c.len() == 4 => emit("constant", None, vec![child(1), child(3)], origin),
            "value" => emit(
                "value",
                (c.len() == 4).then(|| word(1).to_owned()),
                vec![child(c.len() - 1)],
                origin,
            ),
            "statement" => emit(
                "statement",
                None,
                c.iter()
                    .filter(|&&i| !matches!(syntax[i].kind, "NL" | "literal"))
                    .map(|&i| ids[i])
                    .collect(),
                origin,
            ),
            "binding" => emit(
                "binding",
                (word(0) == "implicit").then(|| "implicit".to_owned()),
                c[1..c.len() - 1].iter().map(|&i| ids[i]).collect(),
                origin,
            ),
            "annotation" => child(1),
            "signature" if word(0) == "Set" => emit("setType", None, vec![child(1)], origin),
            "signature" | "codomain" if word(c.len() - 1) == "Prop" => {
                emit("propType", None, vec![], origin)
            }
            "signature" if c.len() == 2 => {
                emit("functionType", None, vec![child(0), child(1)], origin)
            }
            "signature" | "codomain" => child(c.len() - 1),
            "fact" => emit("have", None, vec![child(1), child(3), child(4)], origin),
            "witness" => emit("obtain", None, vec![child(1), child(3), child(5)], origin),
            "item" | "moreName" | "assignment" | "relation" | "order" | "justification"
            | "finish" | "action" => {
                if c.len() == 1 {
                    child(0)
                } else if part.kind == "justification" && syntax[c[0]].kind == "NL" {
                    child(3)
                } else if matches!(part.kind, "moreName" | "assignment") {
                    child(usize::from(part.kind == "moreName"))
                } else {
                    emit(
                        word(0),
                        None,
                        c[1..c.len() - 1].iter().map(|&i| ids[i]).collect(),
                        origin,
                    )
                }
            }
            "cases" => emit("cases", None, vec![child(1), child(3)], origin),
            "branches" => {
                let (a, b) = if c.len() == 8 {
                    (
                        emit("strict", None, vec![child(1), child(3)], c[0]),
                        emit("equality", None, vec![child(5), child(7)], c[4]),
                    )
                } else {
                    (
                        emit("left", None, vec![child(2), child(4)], c[1]),
                        emit("right", None, vec![child(7), child(9)], c[6]),
                    )
                };
                emit("branches", None, vec![a, b], origin)
            }
            "induction" => {
                let base = emit("zero", None, vec![child(6)], c[4]);
                let step = emit("successor", None, vec![child(8), child(9), child(11)], c[7]);
                emit("induction", None, vec![child(1), base, step], origin)
            }
            "chain" => emit(
                "chain",
                None,
                c[2..].iter().map(|&i| ids[i]).collect(),
                origin,
            ),
            "linkStep" => emit(
                "linkStep",
                Some(canonical(word(0)).into()),
                vec![child(1), child(3)],
                origin,
            ),
            "conclusion" => emit(word(0), None, vec![child(1)], origin),
            "since" => emit("since", None, vec![child(1), child(3), child(6)], origin),
            "logic" if word(0) == "specialization" => {
                emit("specialization", None, vec![child(1), child(3)], origin)
            }
            "calculation" => emit("calculation", None, vec![], origin),
            "strict" | "equality" | "successor" => emit(part.kind, None, vec![], origin),
            "reason" if word(0) == "auto" || (c.len() == 2 && word(0) == "automatic") => {
                emit("automatic", None, vec![], origin)
            }
            "reason" if word(0) == "Lean" => emit("explicit", None, vec![child(1)], origin),
            "reason" if matches!(word(0), "admit" | "sorry") => {
                emit("admission", Some(word(0).into()), vec![], origin)
            }
            "reason" => child(0),
            "parts" | "directions" => emit(
                part.kind,
                None,
                c.iter()
                    .filter(|&&i| syntax[i].kind == "proof")
                    .map(|&i| ids[i])
                    .collect(),
                origin,
            ),
            _ => emit(part.kind, None, values(), origin),
        };
        ids.push(id);
    }
    compact(nodes, ids[syntax.len() - 1], |n| &mut n.children)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn branch_roles_are_distinct_from_authored_names() {
        let source = "induction n\ncase zero\nby ?base\ncase succ k previous\nby previous";
        let tree = parse(source, "induction").unwrap();
        assert!(tree.complete && !tree.verified);
        let roles: Vec<_> = tree.ast.iter().map(|n| n.kind.as_str()).collect();
        assert_eq!(
            roles,
            [
                "name",
                "hole",
                "by",
                "proof",
                "zero",
                "name",
                "name",
                "reference",
                "application",
                "by",
                "proof",
                "successor",
                "induction",
            ]
        );
        assert_eq!(tree.ast[4].children, [3]);
        assert_eq!(tree.ast[11].children, [5, 6, 10]);
        assert_eq!(tree.ast[12].children, [0, 4, 11]);
        let names: Vec<_> = tree
            .ast
            .iter()
            .filter(|n| n.kind == "name")
            .map(|n| n.value.as_deref().unwrap())
            .collect();
        assert_eq!(names, ["n", "k", "previous"]);
    }

    #[test]
    fn prose_does_not_introduce_a_comment_or_a_declaration() {
        let source = r#"prose "ℝ -- \"claim\" \\ theorem t""#;
        let tree = parse(source, "document").unwrap();
        assert!(tree.complete);
        assert_eq!(tree.ast.len(), 3);
        assert_eq!(tree.ast[1].kind, "prose");
        assert_eq!(
            tree.ast[0].value.as_deref(),
            Some(r#"ℝ -- "claim" \ theorem t"#)
        );
        assert!(!tree
            .tokens
            .iter()
            .any(|leaf| leaf.token.kind == Kind::Comment));
    }

    #[test]
    fn deep_valid_terms_use_the_heap_and_preserve_their_inner_name() {
        let source = format!("{}x{}", "(".repeat(1_024), ")".repeat(1_024));
        let tree = parse(&source, "term").unwrap();
        assert!(tree.complete);
        assert_eq!(tree.ast.len(), 1);
        assert_eq!(tree.ast[0].value.as_deref(), Some("x"));
        assert_eq!(tree.syntax[tree.ast[0].origin].span, [1024, 1025]);
    }
}
