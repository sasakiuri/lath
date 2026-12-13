//! Lossless concrete syntax leaves. The source owns the text, including trivia.

use crate::Error;
use serde::Serialize;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
    Name,
    Number,
    Space,
    Newline,
    Comment,
    Symbol,
    Unknown,
}

/// A half-open UTF-8 byte range in the original input.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct Token {
    pub kind: Kind,
    pub start: usize,
    pub end: usize,
}

fn invalid_break(ch: char) -> bool {
    matches!(
        ch,
        '\x0b' | '\x0c' | '\x1c'..='\x1e' | '\u{85}' | '\u{2028}' | '\u{2029}'
    )
}

/// Partition the entire input, including unfinished or unsupported syntax.
/// Each iteration consumes a nonempty sequence of complete UTF-8 characters.
/// Match the reference's rejection of ambiguous line breaks even in comments.
pub fn lex(input: &str) -> Result<Vec<Token>, Error> {
    let mut tokens = Vec::new();
    let mut chars = input.char_indices().peekable();
    while let Some((start, ch)) = chars.next() {
        let kind = match ch {
            'a'..='z' | 'A'..='Z' => {
                while chars
                    .next_if(|(_, c)| c.is_ascii_alphanumeric() || *c == '_')
                    .is_some()
                {}
                Kind::Name
            }
            '0'..='9' => {
                while chars.next_if(|(_, c)| c.is_ascii_digit()).is_some() {}
                Kind::Number
            }
            ' ' | '\t' => {
                while chars.next_if(|(_, c)| matches!(c, ' ' | '\t')).is_some() {}
                Kind::Space
            }
            '\n' => Kind::Newline,
            '\r' if chars.next_if(|(_, c)| *c == '\n').is_some() => Kind::Newline,
            '\r' => return Err(Error::new(start, "expected CRLF or LF")),
            c if invalid_break(c) => return Err(Error::new(start, "expected CRLF or LF")),
            '-' if chars.next_if(|(_, c)| *c == '-').is_some() => {
                while chars
                    .next_if(|(_, c)| !matches!(c, '\n' | '\r') && !invalid_break(*c))
                    .is_some()
                {}
                Kind::Comment
            }
            '<' | ':' => {
                chars.next_if(|(_, c)| *c == '=');
                Kind::Symbol
            }
            '≤' | '=' | '∀' | '∃' | 'ℝ' | 'ℕ' | '∈' | '↑' | '(' | ')' | ',' | '.' | '?' | '_'
            | '+' | '*' | '×' | '·' | '^' => Kind::Symbol,
            _ => Kind::Unknown,
        };
        let end = chars.peek().map_or(input.len(), |(i, _)| *i);
        tokens.push(Token { kind, start, end });
    }
    Ok(tokens)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ranges_preserve_trivia_and_multibyte_characters() {
        let text = "a_2\t <= 11 -- ∀ x ∈ ℝ\r\n🦀≤b\n";
        let tokens = lex(text).unwrap();
        let parts: Vec<_> = tokens
            .iter()
            .map(|t| (t.kind, &text[t.start..t.end]))
            .collect();
        assert_eq!(
            parts,
            [
                (Kind::Name, "a_2"),
                (Kind::Space, "\t "),
                (Kind::Symbol, "<="),
                (Kind::Space, " "),
                (Kind::Number, "11"),
                (Kind::Space, " "),
                (Kind::Comment, "-- ∀ x ∈ ℝ"),
                (Kind::Newline, "\r\n"),
                (Kind::Unknown, "🦀"),
                (Kind::Symbol, "≤"),
                (Kind::Name, "b"),
                (Kind::Newline, "\n"),
            ]
        );
        assert!(lex("").unwrap().is_empty());
    }

    #[test]
    fn reject_hidden_line_breaks_at_their_byte_offset() {
        let prefix = "-- ∀ ";
        for separator in [
            '\r', '\x0b', '\x0c', '\x1c', '\x1d', '\x1e', '\u{85}', '\u{2028}', '\u{2029}',
        ] {
            let err = lex(&format!("{prefix}{separator}theorem hidden")).unwrap_err();
            assert_eq!(err.offset, prefix.len());
        }
    }
}
