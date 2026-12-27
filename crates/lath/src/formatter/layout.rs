//! Attach spacing and authorized spellings to the existing lossless leaves.
//! Only the shared grammar assigns roles, block depth and calculation links.

use super::{Error, Kind, Tree, FILE_LIMIT};

#[derive(Clone, Copy)]
pub(super) struct Piece<'s> {
    pub text: &'s str,
    before: usize,
    indent: usize,
}

fn start(tree: &Tree<'_>, id: usize) -> usize {
    let offset = tree.syntax[id].span[0];
    tree.tokens.partition_point(|t| t.token.start < offset)
}

// f(x) and P(0) can lose one pair of argument parentheses. Keep nested
// groups, casts, annotations, composite arguments and proof applications.
fn simple(tree: &Tree<'_>, mut id: usize) -> bool {
    loop {
        let node = &tree.syntax[id];
        if matches!(node.kind, "reference" | "NUM") {
            return true;
        }
        let [child] = node.children.as_slice() else {
            return false;
        };
        id = *child;
    }
}

fn spelling(tree: &Tree<'_>, id: usize, plan: &mut [Piece<'_>]) {
    let node = &tree.syntax[id];
    let c = &node.children;
    let (child, old, new) = match node.kind {
        "strict" => (1, "lt", "strict inequality"),
        "equality" => (1, "eq", "equality"),
        "successor" => (1, "succ", "successor"),
        "calculation" => (0, "calc", "calculation"),
        "reason" => (0, "auto", "automatic reasoning"),
        "order" => (0, "<=", "≤"),
        "factor" => {
            let op = &mut plan[start(tree, c[0])];
            if matches!(op.text, "×" | "·") {
                op.text = "*";
            }
            return;
        }
        "implicitType" => (0, ":", "∈"),
        "typeMark" => (0, "∈", ":"),
        "annotation" => {
            let value = &tree.syntax[c[1]];
            if value.kind != "signature"
                || value.children.len() != 1
                || tree.syntax[value.children[0]].kind != "domain"
            {
                return;
            }
            (0, ":", "∈")
        }
        "expression" | "proposition" if c.len() == 2 && tree.syntax[c[1]].kind == "atom" => {
            if let [open, term, close] = tree.syntax[c[1]].children.as_slice() {
                if simple(tree, *term) {
                    plan[start(tree, *open)].text = "";
                    plan[start(tree, *close)].text = "";
                }
            }
            return;
        }
        _ => return,
    };
    let target = &mut plan[start(tree, c[child])];
    if target.text == old {
        target.text = new;
    }
}

pub(super) fn plan<'s>(tree: &Tree<'s>) -> Vec<Piece<'s>> {
    let mut plan: Vec<_> = tree
        .tokens
        .iter()
        .map(|t| Piece {
            text: t.text,
            before: 1,
            indent: 0,
        })
        .collect();
    let mut pending = vec![(tree.syntax.len() - 1, 0, false)];
    while let Some((id, depth, protected)) = pending.pop() {
        let node = &tree.syntax[id];
        if node.children.is_empty() {
            if node.kind != "NL" {
                plan[start(tree, id)].indent = depth * 2;
            }
            continue;
        }
        if !protected {
            spelling(tree, id, &mut plan);
        }
        match node.kind {
            "parameter" => plan[start(tree, id)].before = 0,
            "power" if plan[start(tree, id)].text == "-" => {
                let operand = &mut plan[start(tree, node.children[1])];
                // Two adjacent minus signs would introduce a line comment.
                if operand.text != "-" {
                    operand.before = 0;
                }
            }
            "linkStep" => plan[start(tree, node.children[2])].before = 2,
            _ => (),
        }
        for (i, &child) in node.children.iter().enumerate() {
            let nested = match node.kind {
                "proof" => true,
                "statement" | "chain" => i >= 2,
                "since" => i == 3,
                _ => false,
            };
            pending.push((
                child,
                depth + usize::from(nested),
                protected || node.kind == "reason",
            ));
        }
    }
    spacing(tree, &mut plan);
    for max in tree
        .syntax
        .iter()
        .filter(|n| n.kind == "maximum" && n.children.len() == 6)
    {
        plan[start(tree, max.children[1])].before = 0;
    }
    for abs in tree.syntax.iter().filter(|n| n.kind == "absolute") {
        plan[start(tree, abs.children[1])].before = 0;
        plan[start(tree, abs.children[2])].before = 0;
    }
    for chain in tree.syntax.iter().filter(|s| s.kind == "chain") {
        align(tree, &chain.children, &mut plan);
    }
    plan
}

fn spacing(tree: &Tree<'_>, plan: &mut [Piece<'_>]) {
    let mut previous = "";
    for (i, (leaf, piece)) in tree.tokens.iter().zip(plan).enumerate() {
        match leaf.token.kind {
            Kind::Space => {
                // Keep even the leading whitespace of a comment-only line.
                piece.before = 0;
                if !previous.is_empty()
                    || !tree
                        .tokens
                        .get(i + 1)
                        .is_some_and(|t| t.token.kind == Kind::Comment)
                {
                    piece.text = "";
                }
                continue;
            }
            Kind::Newline => {
                previous = "";
                piece.before = 0;
                continue;
            }
            Kind::Comment => piece.before = if previous.is_empty() { 0 } else { 2 },
            _ if piece.text.is_empty() => continue,
            _ if previous.is_empty() => piece.before = piece.indent,
            _ if matches!(piece.text, ")" | "}" | "," | ".")
                || matches!(previous, "(" | "{" | "↑" | "¬" | ".") =>
            {
                piece.before = 0
            }
            _ => (),
        }
        previous = piece.text;
    }
}

// All glyphs permitted in a mathematical left endpoint occupy one column
// under the language's scalar-column convention. Never measure UTF-8 bytes.
fn align(tree: &Tree<'_>, chain: &[usize], plan: &mut [Piece<'_>]) {
    let first = (chain[2], chain[3]);
    let others = chain[4..].iter().map(|&next| {
        let c = &tree.syntax[next].children;
        (c[0], c[c.len() - 1])
    });
    let columns: Vec<_> = std::iter::once(first)
        .chain(others)
        .map(|(left, step)| {
            let relation = start(tree, step);
            let width = (start(tree, left)..relation)
                .filter(|&i| tree.tokens[i].token.kind != Kind::Space && !plan[i].text.is_empty())
                .map(|i| plan[i].before + plan[i].text.chars().count())
                .sum::<usize>();
            (relation, width + plan[relation].before)
        })
        .collect();
    let widest = columns.iter().map(|(_, col)| *col).max().unwrap_or(0);
    for (relation, col) in columns {
        plan[relation].before += widest - col;
    }
}

pub(super) fn render(tree: &Tree<'_>, plan: &[Piece<'_>]) -> Result<String, Error> {
    let mut out = String::new();
    for (leaf, piece) in tree.tokens.iter().zip(plan) {
        if piece.text.is_empty() {
            continue;
        }
        if out.len() + piece.before + piece.text.len() > FILE_LIMIT as usize {
            return Err(Error::new(
                leaf.token.start,
                "format.limit: output exceeds the document limit",
            ));
        }
        out.extend(std::iter::repeat_n(' ', piece.before));
        out.push_str(piece.text);
    }
    Ok(out)
}
