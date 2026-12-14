//! Read-only manuscript layout. A candidate passing these syntax checks still
//! requires the service's resolved comparison and proof replay before release.

mod layout;
#[cfg(test)]
mod tests;

use crate::module_files::linux::FILE_LIMIT;
use crate::parser::{self, Tree};
use crate::source::Kind;
use crate::Error;

fn manuscript(source: &str) -> Result<Tree<'_>, Error> {
    if source.len() > FILE_LIMIT as usize {
        return Err(Error::new(
            0,
            "format.limit: input exceeds the document limit",
        ));
    }
    let tree = parser::parse(source, "document")?;
    if let Some(issue) = tree.diagnostics.first() {
        return Err(Error::new(
            issue.span[0],
            "format.syntax: expected a complete manuscript in the supported grammar",
        ));
    }
    Ok(tree)
}

// Compare the actual reparse with permission granted at each *original*
// grammar position. Never normalize the two manuscripts independently:
// that would also permit a reverse edit or an unauthorized new grouping.
fn compare(
    original: &Tree<'_>,
    plan: &[layout::Piece<'_>],
    parsed: &Tree<'_>,
) -> Result<(), Error> {
    let mut actual = parsed.tokens.iter().filter(|t| t.token.kind != Kind::Space);
    for (leaf, piece) in original.tokens.iter().zip(plan) {
        let matches = if leaf.token.kind == Kind::Space {
            true
        } else if leaf.text == piece.text {
            actual
                .next()
                .is_some_and(|t| t.token.kind == leaf.token.kind && t.text == leaf.text)
        } else {
            // A grammar alias can expand into several words. Only a marked
            // pair of argument delimiters may have an empty spelling.
            piece
                .text
                .split_ascii_whitespace()
                .all(|word| actual.next().is_some_and(|t| t.text == word))
        };
        if !matches {
            return Err(Error::new(
                leaf.token.start,
                "format.changed: token, comment or line ending changed",
            ));
        }
    }
    let expected = original
        .ast
        .iter()
        .map(|n| (&n.kind, &n.value, &n.children));
    let found = parsed.ast.iter().map(|n| (&n.kind, &n.value, &n.children));
    if actual.next().is_some() || !expected.eq(found) {
        return Err(Error::new(
            0,
            "format.changed: manuscript structure changed",
        ));
    }
    Ok(())
}

pub(crate) fn format(source: &str) -> Result<String, Error> {
    let original = manuscript(source)?;
    let plan = layout::plan(&original);
    let candidate = layout::render(&original, &plan)?;
    let parsed = manuscript(&candidate)
        .map_err(|_| Error::new(0, "format.changed: candidate failed to reparse"))?;
    compare(&original, &plan, &parsed)?;
    drop(plan);
    drop(original);
    if layout::render(&parsed, &layout::plan(&parsed))? != candidate {
        return Err(Error::new(0, "format.changed: layout did not stabilize"));
    }
    Ok(candidate)
}
