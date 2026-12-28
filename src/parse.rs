//! Recursive-descent parser. A statement ends at the end of its line.

use crate::ast::*;
use crate::diag::{Diag, Span};
use crate::lex::{Part, Token, T};

type R<X> = Result<X, Diag>;

pub const KEYWORDS: &[&str] = &[
    "fn", "proved", "struct", "enum", "service", "impl", "test", "let", "var", "if", "else", "while", "for", "in", "match",
    "return", "break", "continue", "assert", "prove", "scope", "spawn", "provide", "needs", "requires", "ensures",
    "invariant", "move", "copy", "mut", "old", "true", "false", "chan",
];

struct P<'a> {
    toks: &'a [Token],
    i: usize,
    ids: &'a mut usize,
    /// Inside brackets a new line does not end an expression.
    brackets: usize,
    /// In `if x {`, `x {` is not a struct literal.
    no_struct: bool,
    depth: usize,
}

pub fn parse(toks: &[Token], prog: &mut Program) -> R<()> {
    let mut ids = prog.ids;
    let mut p = P { toks, i: 0, ids: &mut ids, brackets: 0, no_struct: false, depth: 0 };
    let r = p.items(prog);
    prog.ids = ids;
    r
}

impl<'a> P<'a> {
    fn cur(&self) -> &'a Token {
        &self.toks[self.i.min(self.toks.len() - 1)]
    }
    fn prev(&self) -> Span {
        self.toks[self.i.max(1) - 1].span
    }
    fn bump(&mut self) -> &'a Token {
        let t = self.cur();
        self.i += 1;
        t
    }
    fn id(&mut self) -> Id {
        *self.ids += 1;
        *self.ids - 1
    }
    fn is(&self, p: &str) -> bool {
        matches!(&self.cur().t, T::P(q) if *q == p)
    }
    fn is_kw(&self, k: &str) -> bool {
        matches!(&self.cur().t, T::Id(s) if s == k)
    }
    fn eat(&mut self, p: &str) -> bool {
        let y = self.is(p);
        self.i += y as usize;
        y
    }
    fn eat_kw(&mut self, k: &str) -> bool {
        let y = self.is_kw(k);
        self.i += y as usize;
        y
    }
    fn unexpected<X>(&self, want: &str) -> R<X> {
        let got = match &self.cur().t {
            T::Id(s) if KEYWORDS.contains(&s.as_str()) => format!("the keyword `{s}`"),
            T::Id(s) => format!("`{s}`"),
            T::Int(n) => format!("`{n}`"),
            T::Str(_) => "a string".into(),
            T::P(p) => format!("`{p}`"),
            T::Eof => "the end".into(),
        };
        Err(Diag::new("N0001", self.cur().span, format!("expected {want}, found {got}")))
    }
    fn need(&mut self, p: &str) -> R<Span> {
        if self.is(p) {
            return Ok(self.bump().span);
        }
        self.unexpected(&format!("`{p}`"))
    }
    fn name(&mut self, what: &str) -> R<(String, Span)> {
        match &self.cur().t {
            T::Id(s) if !KEYWORDS.contains(&s.as_str()) => {
                let s = s.clone();
                Ok((s, self.bump().span))
            }
            _ => self.unexpected(what),
        }
    }
    fn type_name(&mut self, what: &str) -> R<(String, Span)> {
        let (n, s) = self.name(what)?;
        if !n.starts_with(|c: char| c.is_ascii_uppercase()) {
            return Err(Diag::new("N0001", s, format!("{what} starts with a capital letter")));
        }
        Ok((n, s))
    }
    /// `item, item, ..` up to `end`; the opening bracket is already read.
    fn list<X>(&mut self, end: &str, mut item: impl FnMut(&mut Self) -> R<X>) -> R<Vec<X>> {
        let mut out = vec![];
        self.brackets += 1;
        let ns = std::mem::replace(&mut self.no_struct, false);
        while !self.is(end) {
            out.push(item(self)?);
            if !self.eat(",") {
                if !self.is(end) {
                    return self.unexpected(&format!("`,` or `{end}`"));
                }
                break;
            }
        }
        self.no_struct = ns;
        self.brackets -= 1;
        self.need(end)?;
        Ok(out)
    }

    fn items(&mut self, prog: &mut Program) -> R<()> {
        loop {
            let start = self.cur().span;
            if self.cur().t == T::Eof {
                return Ok(());
            }
            if self.eat_kw("struct") {
                let (name, _) = self.type_name("a type name")?;
                self.need("{")?;
                let f = self.list("}", |p| {
                    let (n, s) = p.name("a field name")?;
                    p.need(":")?;
                    Ok((n, p.ty()?, s))
                })?;
                prog.types.push(TypeDef { name, span: start.to(self.prev()), kind: TypeKind::Struct(f) });
            } else if self.eat_kw("enum") {
                let (name, _) = self.type_name("a type name")?;
                self.need("{")?;
                let v = self.list("}", |p| {
                    let (n, s) = p.type_name("a variant name")?;
                    let tys = if p.eat("(") { p.list(")", |p| p.ty())? } else { vec![] };
                    Ok((n, tys, s))
                })?;
                prog.types.push(TypeDef { name, span: start.to(self.prev()), kind: TypeKind::Enum(v) });
            } else if self.eat_kw("service") {
                let (name, _) = self.type_name("a service name")?;
                self.need("{")?;
                let mut methods = vec![];
                while !self.eat("}") {
                    methods.push(self.func(false)?);
                }
                prog.services.push(Service { name, span: start.to(self.prev()), methods });
            } else if self.eat_kw("impl") {
                let (svc, _) = self.type_name("a service name")?;
                if !self.eat_kw("for") {
                    return self.unexpected("`for`");
                }
                let (ty, _) = self.type_name("a type name")?;
                let span = start.to(self.prev());
                self.need("{")?;
                let mut methods = vec![];
                while !self.eat("}") {
                    methods.push(self.func(true)?);
                }
                prog.impls.push(Impl { svc, ty, span, methods });
            } else if self.eat_kw("test") {
                let (name, name_span) = match &self.cur().t {
                    T::Str(p) if matches!(&p[..], [Part::Lit(_)]) => {
                        let Part::Lit(s) = &p[0] else { unreachable!() };
                        (s.clone(), self.bump().span)
                    }
                    _ => return self.unexpected("the test's name as a plain string"),
                };
                let params = if self.eat("(") { self.list(")", |p| p.param())? } else { vec![] };
                let mut f = self.clauses(name, name_span, start, params, Ty::Unit)?;
                f.body = self.block()?;
                prog.tests.push(f);
            } else if self.is_kw("fn") || self.is_kw("proved") {
                let f = self.func(true)?;
                prog.fns.push(f);
            } else {
                return self.unexpected("`fn`, `struct`, `enum`, `service`, `impl` or `test`");
            }
        }
    }

    fn func(&mut self, body: bool) -> R<Func> {
        let start = self.cur().span;
        let proved = self.eat_kw("proved");
        if !self.eat_kw("fn") {
            return self.unexpected("`fn`");
        }
        let (name, name_span) = self.name("a function name")?;
        self.need("(")?;
        let params = self.list(")", |p| p.param())?;
        let ret = if self.eat("->") { self.ty()? } else { Ty::Unit };
        let mut f = self.clauses(name, name_span, start, params, ret)?;
        f.proved = proved;
        if body {
            f.body = self.block()?;
        }
        Ok(f)
    }

    fn param(&mut self) -> R<Param> {
        let mode = if self.eat_kw("mut") {
            Mode::Mut
        } else if self.eat_kw("move") {
            Mode::Move
        } else {
            Mode::Read
        };
        let (name, span) = self.name("a parameter name")?;
        self.need(":")?;
        Ok(Param { id: self.id(), mode, name, ty: self.ty()?, span })
    }

    fn clauses(&mut self, name: String, name_span: Span, start: Span, params: Vec<Param>, ret: Ty) -> R<Func> {
        let (mut needs, mut requires, mut ensures) = (vec![], vec![], vec![]);
        loop {
            if self.eat_kw("needs") {
                loop {
                    needs.push(self.type_name("a service name")?);
                    if !self.eat(",") {
                        break;
                    }
                }
            } else if self.eat_kw("requires") {
                requires.push(self.head()?);
            } else if self.eat_kw("ensures") {
                ensures.push(self.head()?);
            } else {
                break;
            }
        }
        let sig = start.to(self.prev());
        Ok(Func { id: self.id(), name, proved: false, params, ret, needs, requires, ensures, body: Block::default(), sig, name_span })
    }

    fn ty(&mut self) -> R<Ty> {
        if self.eat("[") {
            self.enter()?;
            let t = self.ty()?;
            self.depth -= 1;
            self.need("]")?;
            return Ok(Ty::List(Box::new(t)));
        }
        let (n, s) = self.name("a type")?;
        Ok(match n.as_str() {
            "int" => Ty::Int,
            "bool" => Ty::Bool,
            "str" => Ty::Str,
            "nothing" => Ty::Unit,
            "Option" | "Chan" | "Result" => {
                self.need("[")?;
                self.enter()?;
                let a = Box::new(self.ty()?);
                let t = if n == "Result" {
                    self.need(",")?;
                    Ty::Result(a, Box::new(self.ty()?))
                } else if n == "Option" {
                    Ty::Option(a)
                } else {
                    Ty::Chan(a)
                };
                self.depth -= 1;
                self.need("]")?;
                t
            }
            _ if n.starts_with(|c: char| c.is_ascii_uppercase()) => Ty::Named(n),
            _ => return Err(Diag::new("N0101", s, format!("no type is called `{n}`")).help("the built-in types are int, bool, str, nothing, [T], Option[T], Result[T, E] and Chan[T]")),
        })
    }

    /// Deep nesting must not exhaust the compiler's own stack.
    fn enter(&mut self) -> R<()> {
        self.depth += 1;
        if self.depth > 200 {
            return Err(Diag::new("N0001", self.cur().span, "nested too deeply (more than 200 levels)"));
        }
        Ok(())
    }

    fn block(&mut self) -> R<Block> {
        let start = self.need("{")?;
        self.enter()?;
        let (br, ns) = (std::mem::take(&mut self.brackets), std::mem::replace(&mut self.no_struct, false));
        let mut stmts = vec![];
        while !self.is("}") {
            if !stmts.is_empty() && !self.cur().nl {
                return self.unexpected("a new line before the next statement");
            }
            stmts.push(self.stmt()?);
        }
        self.brackets = br;
        self.no_struct = ns;
        self.depth -= 1;
        let end = self.need("}")?;
        Ok(Block { stmts, span: start.to(end) })
    }

    /// An expression followed by `{`.
    fn head(&mut self) -> R<Expr> {
        let ns = std::mem::replace(&mut self.no_struct, true);
        let e = self.expr();
        self.no_struct = ns;
        e
    }

    fn invs(&mut self) -> R<Vec<Expr>> {
        let mut v = vec![];
        while self.eat_kw("invariant") {
            v.push(self.head()?);
        }
        Ok(v)
    }

    fn stmt(&mut self) -> R<Stmt> {
        let start = self.cur().span;
        let id = self.id();
        let kw = match &self.cur().t {
            T::Id(s) => s.as_str(),
            _ => "",
        };
        let k = match kw {
            "let" | "var" => {
                self.bump();
                let name = if self.eat("_") { None } else { Some(self.name("a name")?.0) };
                let ty = if self.eat(":") { Some(self.ty()?) } else { None };
                self.need("=")?;
                SK::Let { mutable: kw == "var", name, ty, init: self.expr()? }
            }
            "if" => {
                self.bump();
                let cond = self.head()?;
                let then = self.block()?;
                let els = if !self.eat_kw("else") {
                    None
                } else if self.is_kw("if") {
                    self.enter()?;
                    let s = self.stmt()?;
                    self.depth -= 1;
                    Some(Block { span: s.span, stmts: vec![s] })
                } else {
                    Some(self.block()?)
                };
                SK::If { cond, then, els }
            }
            "while" => {
                self.bump();
                SK::While { cond: self.head()?, invs: self.invs()?, body: self.block()? }
            }
            "for" => {
                self.bump();
                let (var, _) = self.name("a name")?;
                if !self.eat_kw("in") {
                    return self.unexpected("`in`");
                }
                let lo = self.head()?;
                if self.eat("..") {
                    SK::Range { var, lo, hi: self.head()?, invs: self.invs()?, body: self.block()? }
                } else {
                    SK::Each { var, list: lo, body: self.block()? }
                }
            }
            "match" => {
                self.bump();
                let on = self.head()?;
                self.need("{")?;
                self.enter()?;
                let mut arms = vec![];
                while !self.eat("}") {
                    arms.push(self.arm()?);
                    self.eat(",");
                }
                self.depth -= 1;
                SK::Match { on, arms }
            }
            "return" => {
                self.bump();
                let none = self.is("}") || self.cur().nl;
                SK::Return(if none { None } else { Some(self.expr()?) })
            }
            "break" => {
                self.bump();
                SK::Break
            }
            "continue" => {
                self.bump();
                SK::Continue
            }
            "assert" => {
                self.bump();
                SK::Assert(self.expr()?)
            }
            "prove" => {
                self.bump();
                SK::Prove(self.expr()?)
            }
            "scope" => {
                self.bump();
                SK::Scope(self.block()?)
            }
            "spawn" => {
                self.bump();
                SK::Spawn(self.expr()?)
            }
            "provide" => {
                self.bump();
                let (svc, _) = self.type_name("a service name")?;
                self.need("=")?;
                // `provide Log = MemLog { lines: [] } {` reads naturally, so a literal is allowed here.
                let val = if matches!(&self.toks.get(self.i + 1).map(|t| &t.t), Some(T::P("{"))) { self.expr()? } else { self.head()? };
                SK::Provide { svc, val, body: self.block()? }
            }
            _ => {
                let e = self.expr()?;
                let op = [("=", None), ("+=", Some(Op::Add)), ("-=", Some(Op::Sub)), ("*=", Some(Op::Mul))];
                match op.iter().find(|(p, _)| self.is(p)) {
                    Some((_, op)) => {
                        self.bump();
                        SK::Assign { place: e, op: *op, rhs: self.expr()? }
                    }
                    None => SK::Expr(e),
                }
            }
        };
        Ok(Stmt { id, span: start.to(self.prev()), k })
    }

    fn arm(&mut self) -> R<Arm> {
        let start = self.cur().span;
        let (mut variant, mut binds) = (None, vec![]);
        if !self.eat("_") {
            variant = Some(self.type_name("a variant or `_`")?.0);
            if self.eat("(") {
                binds = self.list(")", |p| {
                    let id = p.id();
                    let span = p.cur().span;
                    let name = if p.eat("_") { None } else { Some(p.name("a name")?.0) };
                    Ok(Bind { id, name, span })
                })?;
            }
        }
        let span = start.to(self.prev());
        self.need("=>")?;
        let body = if self.is("{") {
            self.block()?
        } else {
            let s = self.stmt()?;
            Block { span: s.span, stmts: vec![s] }
        };
        Ok(Arm { span, variant, binds, body })
    }

    pub fn expr(&mut self) -> R<Expr> {
        self.enter()?;
        let l = self.bin(0)?;
        let r = if self.is("==>") {
            self.bump();
            let r = self.expr()?;
            self.mk(l.span.to(r.span), EK::Bin(Op::Implies, Box::new(l), Box::new(r)))
        } else {
            l
        };
        self.depth -= 1;
        Ok(r)
    }

    fn mk(&mut self, span: Span, k: EK) -> Expr {
        Expr { id: self.id(), span, k }
    }

    fn bin(&mut self, level: usize) -> R<Expr> {
        use Op::*;
        const LEVELS: &[&[(&str, Op)]] = &[
            &[("||", Or)],
            &[("&&", And)],
            &[("==", Eq), ("!=", Ne), ("<=", Le), (">=", Ge), ("<", Lt), (">", Gt)],
            &[("+", Add), ("-", Sub)],
            &[("*", Mul), ("/", Div), ("%", Rem)],
        ];
        if level == LEVELS.len() {
            return self.unary();
        }
        let mut l = self.bin(level + 1)?;
        let mut n = 0;
        while let Some((_, op)) = LEVELS[level].iter().find(|(p, _)| self.is(p)) {
            // `-` could start the next statement; `&&` and `||` could not.
            if self.cur().nl && self.brackets == 0 && level > 1 {
                break;
            }
            n += 1;
            if n > 1 && level == 2 {
                return Err(Diag::new("N0001", self.cur().span, "comparisons cannot be chained").help("write `a < b && b < c`"));
            }
            if n > 500 {
                return Err(Diag::new("N0001", self.cur().span, "expression is too long"));
            }
            self.bump();
            let r = self.bin(level + 1)?;
            l = self.mk(l.span.to(r.span), EK::Bin(*op, Box::new(l), Box::new(r)));
        }
        Ok(l)
    }

    fn unary(&mut self) -> R<Expr> {
        let s = self.cur().span;
        let wrap: fn(Box<Expr>) -> EK = if self.is("-") {
            EK::Neg
        } else if self.is("!") {
            EK::Not
        } else if self.is_kw("move") {
            EK::Move
        } else if self.is_kw("copy") {
            EK::Copy
        } else if self.is_kw("mut") {
            EK::Mut
        } else {
            return self.postfix();
        };
        self.bump();
        self.enter()?;
        let e = self.unary()?;
        self.depth -= 1;
        Ok(self.mk(s.to(e.span), wrap(Box::new(e))))
    }

    fn postfix(&mut self) -> R<Expr> {
        let mut e = self.atom()?;
        let mut n = 0;
        loop {
            n += 1;
            if n > 200 {
                return Err(Diag::new("N0001", self.cur().span, "expression is too long"));
            }
            let same = !self.cur().nl;
            if self.is(".") {
                self.bump();
                let (f, s) = self.name("a field name")?;
                e = self.mk(e.span.to(s), EK::Field(Box::new(e), f));
            } else if same && self.eat("(") {
                let a = self.list(")", |p| p.expr())?;
                e = self.mk(e.span.to(self.prev()), EK::Call(Box::new(e), a));
            } else if same && self.eat("[") {
                let ix = self.list("]", |p| p.expr())?;
                if ix.len() != 1 {
                    return Err(Diag::new("N0001", e.span.to(self.prev()), "expected one index"));
                }
                let ix = ix.into_iter().next().unwrap();
                e = self.mk(e.span.to(self.prev()), EK::Index(Box::new(e), Box::new(ix)));
            } else if same && self.eat("?") {
                e = self.mk(e.span.to(self.prev()), EK::Try(Box::new(e)));
            } else {
                return Ok(e);
            }
        }
    }

    fn atom(&mut self) -> R<Expr> {
        let tok = self.cur();
        let s = tok.span;
        let k = match &tok.t {
            T::Int(n) => {
                self.bump();
                EK::Int(*n)
            }
            T::Str(parts) => {
                self.bump();
                let mut out = vec![];
                for p in parts {
                    out.push(match p {
                        Part::Lit(s) => StrPart::Lit(s.clone()),
                        Part::Code(toks) => {
                            let mut q = P { toks, i: 0, ids: self.ids, brackets: 1, no_struct: false, depth: self.depth };
                            let e = q.expr()?;
                            if q.cur().t != T::Eof {
                                return q.unexpected("`}`");
                            }
                            StrPart::Expr(e)
                        }
                    });
                }
                EK::Str(out)
            }
            T::P("(") => {
                self.bump();
                let mut v = self.list(")", |p| p.expr())?;
                if v.len() != 1 {
                    return Err(Diag::new("N0001", s.to(self.prev()), "expected one expression in `( )`"));
                }
                let mut e = v.pop().unwrap();
                e.span = s.to(self.prev());
                return Ok(e);
            }
            T::P("[") => {
                self.bump();
                EK::List(self.list("]", |p| p.expr())?)
            }
            T::Id(n) => match n.as_str() {
                "true" | "false" => {
                    self.bump();
                    EK::Bool(n == "true")
                }
                "old" => {
                    self.bump();
                    self.need("(")?;
                    let mut v = self.list(")", |p| p.expr())?;
                    if v.len() != 1 {
                        return Err(Diag::new("N0001", s.to(self.prev()), "`old` takes one expression"));
                    }
                    EK::Old(Box::new(v.pop().unwrap()))
                }
                "chan" => {
                    self.bump();
                    self.need("[")?;
                    let t = self.ty()?;
                    self.need("]")?;
                    self.need("(")?;
                    let mut v = self.list(")", |p| p.expr())?;
                    if v.len() != 1 {
                        return Err(Diag::new("N0001", s.to(self.prev()), "a channel needs its capacity, as in `chan[int](8)`"));
                    }
                    EK::Chan(t, Box::new(v.pop().unwrap()))
                }
                _ => {
                    let (n, _) = self.name("an expression")?;
                    if self.is("{") && !self.no_struct && n.starts_with(|c: char| c.is_ascii_uppercase()) {
                        self.bump();
                        let f = self.list("}", |p| {
                            let (n, _) = p.name("a field name")?;
                            p.need(":")?;
                            Ok((n, p.expr()?))
                        })?;
                        EK::Struct(n, f)
                    } else {
                        EK::Name(n)
                    }
                }
            },
            _ => return self.unexpected("an expression"),
        };
        Ok(self.mk(s.to(self.prev()), k))
    }
}
