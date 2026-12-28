//! Diagnostics: one stable code per problem, for people and for tools.

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Span {
    pub file: usize,
    pub lo: usize,
    pub hi: usize,
}

impl Span {
    pub fn to(self, o: Span) -> Span {
        Span { file: self.file, lo: self.lo, hi: o.hi.max(self.lo) }
    }
}

pub struct Source {
    pub name: String,
    pub text: String,
}

impl Source {
    /// 1-based line and column (in characters).
    pub fn line_col(&self, at: usize) -> (usize, usize) {
        let before = &self.text[..at.min(self.text.len())];
        let start = before.rfind('\n').map_or(0, |i| i + 1);
        (before.matches('\n').count() + 1, before[start..].chars().count() + 1)
    }
}

/// A replacement a tool can apply without guessing.
#[derive(Clone, Debug)]
pub struct Fix {
    pub span: Span,
    pub text: String,
}

#[derive(Clone, Debug)]
pub struct Diag {
    pub code: &'static str,
    pub error: bool,
    pub span: Span,
    pub msg: String,
    pub help: String,
    pub fix: Option<Fix>,
}

impl Diag {
    pub fn new(code: &'static str, span: Span, msg: impl Into<String>) -> Diag {
        Diag { code, error: true, span, msg: msg.into(), help: String::new(), fix: None }
    }
    pub fn help(mut self, h: impl Into<String>) -> Diag {
        self.help = h.into();
        self
    }
    pub fn fix(mut self, span: Span, text: impl Into<String>) -> Diag {
        self.fix = Some(Fix { span, text: text.into() });
        self
    }
    pub fn warn(mut self) -> Diag {
        self.error = false;
        self
    }

    pub fn render(&self, srcs: &[Source]) -> String {
        let s = &srcs[self.span.file];
        let (line, col) = s.line_col(self.span.lo);
        let text = s.text.lines().nth(line - 1).unwrap_or("");
        let len = s.text[self.span.lo.min(s.text.len())..self.span.hi.min(s.text.len())]
            .lines()
            .next()
            .map_or(1, |l| l.chars().count().max(1));
        let kind = if self.error { "error" } else { "warning" };
        let gutter = " ".repeat(line.to_string().len());
        let mut out = format!(
            "{kind}[{}]: {}\n{gutter}--> {}:{line}:{col}\n{gutter} |\n{line} | {text}\n{gutter} | {}{}\n",
            self.code,
            self.msg,
            s.name,
            " ".repeat(col - 1),
            "^".repeat(len)
        );
        if !self.help.is_empty() {
            out += &format!("{gutter} = help: {}\n", self.help);
        }
        out
    }

    pub fn json(&self, srcs: &[Source]) -> String {
        let s = &srcs[self.span.file];
        let (l, c) = s.line_col(self.span.lo);
        let (el, ec) = s.line_col(self.span.hi);
        let fix = match &self.fix {
            Some(f) => format!(
                "{{\"file\":{},\"start\":{},\"end\":{},\"text\":{}}}",
                quote(&srcs[f.span.file].name),
                f.span.lo,
                f.span.hi,
                quote(&f.text)
            ),
            None => "null".into(),
        };
        format!(
            "{{\"code\":\"{}\",\"severity\":\"{}\",\"file\":{},\"line\":{l},\"col\":{c},\"end_line\":{el},\"end_col\":{ec},\"message\":{},\"help\":{},\"fix\":{fix}}}",
            self.code,
            if self.error { "error" } else { "warning" },
            quote(&s.name),
            quote(&self.msg),
            quote(&self.help),
        )
    }
}

/// A JSON string literal.
pub fn quote(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o += "\\\"",
            '\\' => o += "\\\\",
            '\n' => o += "\\n",
            '\t' => o += "\\t",
            '\r' => o += "\\r",
            c if (c as u32) < 0x20 => o += &format!("\\u{:04x}", c as u32),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

/// `nemo explain CODE`.
pub const CODES: &[(&str, &str, &str)] = &[
    ("N0001", "Syntax error", "The text does not match the grammar. The message names what was expected."),
    ("N0101", "Unknown name", "No variable, function, type, field, variant or service has this name here."),
    ("N0102", "Type mismatch", "An expression has a different type from the one its place needs. Nemo never converts types silently."),
    ("N0103", "Wrong arguments", "The call has the wrong number of arguments, or an argument is passed in the wrong mode.\nA parameter `x: T` reads, `mut x: T` may change the caller's value and `move x: T` takes it.\nThe call must say the same: `f(x)`, `f(mut x)`, `f(move x)`."),
    ("N0104", "Match is not exhaustive", "A `match` must cover every variant, or end with `_`. Adding a variant later then shows every place to update."),
    ("N0105", "Name defined twice", "Two items, fields, variants or parameters have the same name, or a local hides another local."),
    ("N0106", "Type contains itself", "A struct or enum would need infinite space. Put the inner value in a list, `[T]`."),
    ("N0107", "Function can end without a value", "Every path through a function with a result must `return`."),
    ("N0108", "Not allowed in a contract", "A contract must be readable without running the program: arithmetic, comparisons, fields, indexing, `len(..)`, `is_ok(..)` and friends, `old(..)` and `result`.\nIt cannot call functions or change anything."),
    ("N0109", "Not allowed here", "The statement or expression only makes sense in another place, such as `break` outside a loop."),
    ("N0201", "Say `move` or `copy`", "The value owns memory, so handing it over must be visible.\n`move x` gives it away and `x` can no longer be used. `copy x` makes a second, independent value."),
    ("N0202", "Used after move", "The value was given away on some path before this line. Use `copy` at the earlier place, or assign a new value first."),
    ("N0203", "Cannot be changed", "Only `var` locals and `mut` parameters can be changed. `let` locals and plain parameters are read-only."),
    ("N0204", "Conflicting access", "One call would change or move a value while another argument still refers to it.\nEvaluate one of them first and keep it in a `let`."),
    ("N0205", "Value is in use", "A loop, a `match` arm or a running task still reads this value, so it cannot be changed or moved until that ends."),
    ("N0206", "Cannot be moved", "Only a whole local, or a `move` parameter, can be moved. For a field, an element or a borrowed value use `copy`, or `take(mut place)`, which leaves an empty value behind."),
    ("N0301", "Result ignored", "The call returns a `Result` or an `Option` and nothing looks at it. Handle it with `match` or `?`, or drop it on purpose with `let _ = ..`."),
    ("N0401", "Service not available", "The function uses a service that its signature does not list. Add it to `needs`, or wrap the code in `provide`."),
    ("N0402", "Service not used", "The signature asks for a service that the body never uses."),
    ("N0403", "Task could outlive what it uses", "A task may only borrow values and services that were created outside its `scope` block, because the block waits for the task at its end."),
    ("N0501", "Not proved", "The function is marked `proved`, or the statement is `prove`, and the prover could not show this.\nAdd a `requires`, a loop `invariant` or an earlier `assert`. The prover knows integers, lengths and fields; it does not know what is inside lists or strings."),
    ("N0502", "Not allowed in a proved function", "A `proved` function cannot use services, tasks or channels, and can only call other `proved` functions."),
    ("N0504", "Always fails", "Every run that reaches this line stops here with an error."),
];
