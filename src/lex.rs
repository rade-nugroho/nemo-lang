use crate::diag::{Diag, Span};

#[derive(Clone, Debug, PartialEq)]
pub enum T {
    Id(String),
    Int(i128),
    Str(Vec<Part>),
    /// Punctuation and operators.
    P(&'static str),
    Eof,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Part {
    Lit(String),
    Code(Vec<Token>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Token {
    pub t: T,
    pub span: Span,
    /// First token on its line.
    pub nl: bool,
}

pub struct Lexed {
    pub toks: Vec<Token>,
    pub comments: Vec<Span>,
}

const PUNCT: &[&str] = &[
    "==>", "..", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "*=", "(", ")", "[", "]", "{", "}", ",",
    ":", ".", "?", "=", "<", ">", "+", "-", "*", "/", "%", "!", "_",
];

pub fn lex(src: &str, file: usize) -> Result<Lexed, Diag> {
    lex_range(src, file, 0, src.len())
}

fn lex_range(src: &str, file: usize, start: usize, end: usize) -> Result<Lexed, Diag> {
    let b = src.as_bytes();
    let (mut i, mut nl) = (start, true);
    let (mut toks, mut comments) = (vec![], vec![]);
    while i < end {
        let c = b[i];
        if c == b'\n' {
            nl = true;
            i += 1;
            continue;
        }
        if c == b' ' || c == b'\t' || c == b'\r' {
            i += 1;
            continue;
        }
        if src[i..end].starts_with("//") {
            let e = src[i..end].find('\n').map_or(end, |n| i + n);
            comments.push(Span { file, lo: i, hi: e });
            i = e;
            continue;
        }
        let lo = i;
        let t = if c.is_ascii_alphabetic() || (c == b'_' && i + 1 < end && (b[i + 1].is_ascii_alphanumeric() || b[i + 1] == b'_')) {
            while i < end && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            T::Id(src[lo..i].into())
        } else if c.is_ascii_digit() {
            while i < end && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let digits: String = src[lo..i].chars().filter(|c| *c != '_').collect();
            match digits.parse::<i128>() {
                Ok(v) if v <= 1 << 63 => T::Int(v),
                _ => return Err(Diag::new("N0001", Span { file, lo, hi: i }, "not a 64-bit decimal integer")),
            }
        } else if c == b'"' {
            let (t, e) = string(src, file, i, end)?;
            i = e;
            t
        } else if let Some(p) = PUNCT.iter().find(|p| src[i..end].starts_with(**p)) {
            i += p.len();
            T::P(p)
        } else {
            let ch = src[i..].chars().next().unwrap();
            let hi = i + ch.len_utf8();
            return Err(Diag::new("N0001", Span { file, lo, hi }, format!("unexpected character `{ch}`")));
        };
        toks.push(Token { t, span: Span { file, lo, hi: i }, nl });
        nl = false;
    }
    toks.push(Token { t: T::Eof, span: Span { file, lo: end, hi: end }, nl: true });
    Ok(Lexed { toks, comments })
}

/// `"text {expr} text"`. `{{` and `}}` are literal braces.
fn string(src: &str, file: usize, start: usize, end: usize) -> Result<(T, usize), Diag> {
    let err = |lo: usize, hi: usize, m: &str| Diag::new("N0001", Span { file, lo, hi }, m);
    let b = src.as_bytes();
    let (mut parts, mut lit, mut i) = (vec![], String::new(), start + 1);
    loop {
        if i >= end || b[i] == b'\n' {
            return Err(err(start, i, "string is not closed on its line"));
        }
        match b[i] {
            b'"' => {
                if !lit.is_empty() || parts.is_empty() {
                    parts.push(Part::Lit(lit));
                }
                return Ok((T::Str(parts), i + 1));
            }
            b'\\' => {
                lit.push(match b.get(i + 1) {
                    Some(b'n') => '\n',
                    Some(b't') => '\t',
                    Some(b'"') => '"',
                    Some(b'\\') => '\\',
                    _ => return Err(err(i, i + 1, "unknown escape").help("use \\n, \\t, \\\" or \\\\")),
                });
                i += 2;
            }
            b'{' if b.get(i + 1) == Some(&b'{') => {
                lit.push('{');
                i += 2;
            }
            b'}' => {
                if b.get(i + 1) != Some(&b'}') {
                    return Err(err(i, i + 1, "write `}}` for a brace in a string"));
                }
                lit.push('}');
                i += 2;
            }
            b'{' => {
                let e = match src[i..end].find(['}', '"', '\n']) {
                    Some(n) if b[i + n] == b'}' => i + n,
                    _ => return Err(err(i, i + 1, "`{` in a string starts an expression").help("write `{{` for a brace")),
                };
                if !lit.is_empty() {
                    parts.push(Part::Lit(std::mem::take(&mut lit)));
                }
                parts.push(Part::Code(lex_range(src, file, i + 1, e)?.toks));
                i = e + 1;
            }
            _ => {
                let ch = src[i..].chars().next().unwrap();
                lit.push(ch);
                i += ch.len_utf8();
            }
        }
    }
}
