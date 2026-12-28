//! `nemo fmt`: one layout for everyone. It keeps your line breaks and decides
//! everything else: indentation, spaces and blank lines.

use crate::diag::Diag;
use crate::lex::{lex, T};
use crate::parse::KEYWORDS;

/// Names, values and closing brackets: what can stand left of a call or an operator.
fn ends_value(t: &T) -> bool {
    match t {
        T::Id(s) => !KEYWORDS.contains(&s.as_str()) || s == "true" || s == "false",
        T::Int(_) | T::Str(_) => true,
        T::P(p) => matches!(*p, ")" | "]" | "}" | "?" | "_"),
        T::Eof => false,
    }
}

pub fn format(src: &str, file: usize) -> Result<String, Diag> {
    let lexed = lex(src, file)?;
    // Comments travel with the tokens; `None` is a comment.
    let mut items: Vec<(usize, usize, Option<&T>)> = lexed.toks.iter().filter(|t| t.t != T::Eof).map(|t| (t.span.lo, t.span.hi, Some(&t.t))).collect();
    items.extend(lexed.comments.iter().map(|c| (c.lo, c.hi, None)));
    items.sort_by_key(|i| i.0);

    let mut out = String::new();
    // For each open bracket: does it indent? Only the first one opened on a line does.
    let mut open: Vec<bool> = vec![];
    let mut line_indents = false;
    let mut unary = false;
    let mut prev: Option<(usize, Option<&T>)> = None;
    for (n, &(lo, hi, t)) in items.iter().enumerate() {
        let breaks = prev.map_or(0, |p| src[p.0..lo].matches('\n').count());
        let closing = matches!(t, Some(T::P(")" | "]" | "}")));
        let closed = if closing { open.pop() } else { None };
        if prev.is_none() || breaks > 0 {
            let after_open = matches!(prev, Some((_, Some(T::P("(" | "[" | "{")))));
            out += if breaks > 1 && !after_open && !closing { "\n\n" } else if breaks > 0 { "\n" } else { "" };
            let clause = matches!(t, Some(T::Id(s)) if matches!(s.as_str(), "needs" | "requires" | "ensures" | "invariant"));
            // `})` closes two brackets, but only one of them had indented.
            let more = if closing { items[n + 1..].iter().take_while(|i| matches!(i.2, Some(T::P(")" | "]" | "}"))) && !src[hi..i.0].contains('\n')).count() } else { 0 };
            let depth = open[..open.len().saturating_sub(more)].iter().filter(|o| **o).count() + clause as usize;
            out += &"    ".repeat(depth);
            line_indents = false;
        } else if let Some((_, p)) = prev {
            if space(p, t, unary) {
                out.push(' ');
            }
        }
        if closed == Some(true) {
            line_indents = false;
        }
        unary = matches!(t, Some(T::P("-" | "!"))) && (breaks > 0 || !matches!(prev, Some((_, Some(p))) if ends_value(p)));
        if matches!(t, Some(T::P("(" | "[" | "{"))) {
            open.push(!line_indents);
            line_indents = true;
        }
        out += src[lo..hi].trim_end();
        prev = Some((hi, t));
    }
    if !out.is_empty() {
        out.push('\n');
    }
    Ok(out)
}

fn space(a: Option<&T>, b: Option<&T>, unary: bool) -> bool {
    let (Some(a), Some(b)) = (a, b) else { return true };
    let value = ends_value(a);
    match (a, b) {
        _ if unary => false,
        (T::P("{"), T::P("}")) => false,
        (T::P("(" | "[" | "." | ".."), _) => false,
        (_, T::P(")" | "]" | "," | "." | ".." | ":" | "?")) => false,
        (T::Id(k), T::P("(")) if k == "old" => false,
        (T::Id(k), T::P("[")) if k == "chan" => false,
        (_, T::P("(" | "[")) => !value,
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::format;

    #[test]
    fn layout() {
        let ugly = "fn  f( x:int,y : [int] )->int\nrequires x>-1\n{\n\n\n  // why\n  let z=y[ 0 ]*-x  // tail\n\n\n  if !g( mut y,[1 ,2]){ return z }\n  h(P{\na:1,\nb:0..2,\n})\n}\n\n";
        let nice = "fn f(x: int, y: [int]) -> int\n    requires x > -1\n{\n    // why\n    let z = y[0] * -x // tail\n\n    if !g(mut y, [1, 2]) { return z }\n    h(P {\n        a: 1,\n        b: 0..2,\n    })\n}\n";
        assert_eq!(format(ugly, 0).unwrap(), nice);
        assert_eq!(format(nice, 0).unwrap(), nice);
    }
}
