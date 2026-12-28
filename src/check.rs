//! Names, types, visible effects and the rules for contracts.

use crate::ast::*;
use crate::diag::{Diag, Span};
use std::collections::{HashMap, HashSet};

pub const NATIVE: &[&str] = &["Console", "Clock", "Files", "Random", "Args"];

#[derive(Clone, Debug, PartialEq)]
pub enum Callee {
    Fn(usize),
    /// Variant number `usize` of the call's own type.
    Variant(usize),
    Builtin(&'static str),
    Svc(String, usize),
}

/// How a variable is stored.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum VK {
    Val,
    Ref,
    MutRef,
}

#[derive(Clone, Debug)]
pub struct Var {
    pub name: String,
    pub ty: Ty,
    pub kind: VK,
    pub mutable: bool,
    /// Number of `scope` blocks around the declaration.
    pub scope: usize,
}

#[derive(Default)]
pub struct Info {
    pub ty: Vec<Ty>,
    pub call: HashMap<Id, Callee>,
    /// Variables by the id of the name, `let`, loop, parameter or binding.
    pub var: HashMap<Id, usize>,
    pub vars: Vec<Var>,
    /// `None`, `Color.Red`: a variant without a payload.
    pub unit_variant: HashMap<Id, usize>,
    /// The variable `result` of a function, by function id.
    pub result: HashMap<Id, usize>,
}

pub struct Env<'a> {
    pub prog: &'a Program,
    pub types: HashMap<&'a str, &'a TypeDef>,
    pub fns: HashMap<&'a str, usize>,
    pub svcs: HashMap<&'a str, &'a Service>,
}

impl<'a> Env<'a> {
    pub fn new(prog: &'a Program) -> Env<'a> {
        Env {
            prog,
            types: prog.types.iter().map(|t| (t.name.as_str(), t)).collect(),
            fns: prog.fns.iter().enumerate().map(|(i, f)| (f.name.as_str(), i)).collect(),
            svcs: prog.services.iter().map(|s| (s.name.as_str(), s)).collect(),
        }
    }
    pub fn fields(&self, t: &Ty) -> Option<&'a [(String, Ty, Span)]> {
        match t {
            Ty::Named(n) => match &self.types.get(n.as_str())?.kind {
                TypeKind::Struct(f) => Some(f),
                _ => None,
            },
            _ => None,
        }
    }
    pub fn variants(&self, t: &Ty) -> Option<Vec<(String, Vec<Ty>)>> {
        match t {
            Ty::Option(t) => Some(vec![("None".into(), vec![]), ("Some".into(), vec![(**t).clone()])]),
            Ty::Result(a, b) => {
                let ok = if **a == Ty::Unit { vec![] } else { vec![(**a).clone()] };
                Some(vec![("Ok".into(), ok), ("Err".into(), vec![(**b).clone()])])
            }
            Ty::Named(n) => match &self.types.get(n.as_str())?.kind {
                TypeKind::Enum(v) => Some(v.iter().map(|(n, t, _)| (n.clone(), t.clone())).collect()),
                _ => None,
            },
            _ => None,
        }
    }
    /// Types stored inside a value of `t` without a list in between.
    pub fn inline_parts(&self, t: &Ty) -> Vec<Ty> {
        if let Some(f) = self.fields(t) {
            return f.iter().map(|f| f.1.clone()).collect();
        }
        self.variants(t).into_iter().flatten().flat_map(|v| v.1).collect()
    }
}

/// Values of these types own memory, so copies and moves are written out.
pub fn owned(t: &Ty) -> bool {
    !matches!(t, Ty::Int | Ty::Bool | Ty::Unit | Ty::Bad)
}

/// `return x` hands over a whole local: it ends there anyway.
pub fn returned_local(e: &Expr, info: &Info) -> bool {
    matches!(e.k, EK::Name(_)) && info.var.get(&e.id).is_some_and(|v| info.vars[*v].kind == VK::Val)
}

#[derive(Clone, Copy, PartialEq)]
enum Ctx {
    Code,
    Contract,
    Ensures,
}

struct C<'a> {
    env: Env<'a>,
    info: Info,
    errs: Vec<Diag>,
    /// Names in view, innermost last.
    names: Vec<(String, usize)>,
    ret: Ty,
    ctx: Ctx,
    in_old: bool,
    loops: usize,
    scopes: usize,
    /// Available services and the `scope` depth where each was provided.
    needs: Vec<(String, usize)>,
    used: HashSet<String>,
    proved: bool,
}

pub fn check(prog: &Program) -> (Info, Vec<Diag>) {
    let mut c = C {
        env: Env::new(prog),
        info: Info { ty: vec![Ty::Bad; prog.ids], ..Info::default() },
        errs: vec![],
        names: vec![],
        ret: Ty::Unit,
        ctx: Ctx::Code,
        in_old: false,
        loops: 0,
        scopes: 0,
        needs: vec![],
        used: HashSet::new(),
        proved: false,
    };
    c.decls();
    for f in prog.fns.iter().chain(&prog.tests) {
        c.func(f, None);
    }
    for i in &prog.impls {
        c.implementation(i);
        for m in &i.methods {
            c.func(m, Some(&i.ty));
        }
    }
    (c.info, c.errs)
}

impl<'a> C<'a> {
    fn err(&mut self, code: &'static str, span: Span, msg: impl Into<String>) {
        self.errs.push(Diag::new(code, span, msg));
    }
    fn err_help(&mut self, code: &'static str, span: Span, msg: impl Into<String>, help: impl Into<String>) {
        self.errs.push(Diag::new(code, span, msg).help(help));
    }

    fn twice<'x>(&mut self, items: impl Iterator<Item = (&'x str, Span)>) {
        let mut seen = HashSet::new();
        for (n, s) in items {
            if !seen.insert(n) {
                self.err("N0105", s, format!("`{n}` is defined twice"));
            }
        }
    }

    fn valid(&mut self, t: &Ty, span: Span, chan_ok: bool) {
        match t {
            Ty::Named(n) if !self.env.types.contains_key(n.as_str()) => {
                self.err("N0101", span, format!("no type is called `{n}`"));
            }
            Ty::Chan(t) => {
                if !chan_ok {
                    self.err("N0109", span, "a channel can only be a local or a parameter");
                }
                self.valid(t, span, false);
            }
            Ty::List(t) | Ty::Option(t) => {
                if **t == Ty::Unit {
                    self.err("N0109", span, "`nothing` is only useful as a result, or as in `Result[nothing, str]`");
                }
                self.valid(t, span, false)
            }
            Ty::Result(a, b) => {
                self.valid(a, span, false);
                self.valid(b, span, false);
                if **b == Ty::Unit {
                    self.err("N0109", span, "an error must say something");
                }
            }
            _ => {}
        }
    }

    fn decls(&mut self) {
        let p = self.env.prog;
        self.twice(p.types.iter().map(|t| (t.name.as_str(), t.span)).chain(p.services.iter().map(|s| (s.name.as_str(), s.span))));
        self.twice(p.fns.iter().map(|f| (f.name.as_str(), f.name_span)));
        self.twice(p.tests.iter().map(|f| (f.name.as_str(), f.name_span)));
        for f in &p.fns {
            if BUILTINS.contains(&f.name.as_str()) {
                self.err("N0105", f.name_span, format!("`{}` is a built-in function", f.name));
            }
        }
        for t in &p.types {
            if ["Option", "Result", "Chan"].contains(&t.name.as_str()) {
                self.err("N0105", t.span, format!("`{}` is a built-in type", t.name));
            }
            match &t.kind {
                TypeKind::Struct(f) => {
                    self.twice(f.iter().map(|f| (f.0.as_str(), f.2)));
                    for (_, ty, s) in f {
                        self.valid(ty, *s, false);
                        if *ty == Ty::Unit {
                            self.err("N0109", *s, "a field cannot be `nothing`");
                        }
                    }
                }
                TypeKind::Enum(v) => {
                    self.twice(v.iter().map(|v| (v.0.as_str(), v.2)));
                    if v.is_empty() {
                        self.err("N0109", t.span, "an enum needs at least one variant");
                    }
                    for (_, tys, s) in v {
                        for ty in tys {
                            self.valid(ty, *s, false);
                            if *ty == Ty::Unit {
                                self.err("N0109", *s, "a payload cannot be `nothing`");
                            }
                        }
                    }
                }
            }
            if self.contains_itself(&Ty::Named(t.name.clone()), &t.name, &mut HashSet::new()) {
                self.err_help("N0106", t.span, format!("`{}` contains itself", t.name), format!("put the inner value in a list: `[{}]`", t.name));
            }
        }
        for s in &p.services {
            self.twice(s.methods.iter().map(|m| (m.name.as_str(), m.name_span)));
            for m in &s.methods {
                self.sig(m);
                if let Some(e) = m.requires.iter().chain(&m.ensures).next() {
                    self.err("N0108", e.span, "service functions cannot have contracts yet");
                }
                if let Some((_, s)) = m.needs.first() {
                    self.err("N0109", *s, "a service function cannot need other services");
                }
            }
        }
    }

    fn contains_itself(&self, t: &Ty, name: &str, seen: &mut HashSet<Ty>) -> bool {
        self.env.inline_parts(t).iter().any(|p| matches!(p, Ty::Named(n) if n == name) || (seen.insert(p.clone()) && self.contains_itself(p, name, seen)))
    }

    fn sig(&mut self, f: &Func) {
        self.twice(f.params.iter().map(|p| (p.name.as_str(), p.span)));
        for p in &f.params {
            self.valid(&p.ty, p.span, p.mode == Mode::Read);
            if p.ty == Ty::Unit {
                self.err("N0109", p.span, "a parameter cannot be `nothing`");
            }
        }
        self.valid(&f.ret, f.sig, false);
        self.twice(f.needs.iter().map(|n| (n.0.as_str(), n.1)));
        for (n, s) in &f.needs {
            if !self.env.svcs.contains_key(n.as_str()) {
                self.err("N0101", *s, format!("no service is called `{n}`"));
            }
        }
    }

    fn implementation(&mut self, i: &Impl) {
        if self.env.fields(&Ty::Named(i.ty.clone())).is_none() {
            self.err("N0101", i.span, format!("no struct is called `{}`", i.ty));
        }
        self.twice(i.methods.iter().map(|m| (m.name.as_str(), m.name_span)));
        let n = self.env.prog.impls.iter().filter(|j| j.svc == i.svc && j.ty == i.ty).count();
        if n > 1 {
            self.err("N0105", i.span, format!("`{}` for `{}` is implemented twice", i.svc, i.ty));
        }
        let Some(svc) = self.env.svcs.get(i.svc.as_str()).copied() else {
            return self.err("N0101", i.span, format!("no service is called `{}`", i.svc));
        };
        for want in &svc.methods {
            match i.methods.iter().find(|m| m.name == want.name) {
                None => self.err("N0104", i.span, format!("`{}` is missing from this implementation of `{}`", want.name, i.svc)),
                Some(m) => {
                    let sig = |f: &Func| (f.params.iter().map(|p| (p.mode, p.ty.clone())).collect::<Vec<_>>(), f.ret.clone());
                    if sig(m) != sig(want) {
                        self.err("N0102", m.name_span, format!("`{}` has a different signature in `{}`", m.name, i.svc));
                    }
                }
            }
        }
        for m in &i.methods {
            if !svc.methods.iter().any(|w| w.name == m.name) {
                self.err("N0101", m.name_span, format!("`{}` has no function `{}`", i.svc, m.name));
            }
            if let Some(e) = m.requires.iter().chain(&m.ensures).next() {
                self.err("N0108", e.span, "service functions cannot have contracts yet");
            }
            if let Some((_, s)) = m.needs.first() {
                self.err("N0109", *s, "a service function cannot need other services");
            }
            if m.proved {
                self.err("N0502", m.name_span, "a service function cannot be `proved`");
            }
        }
    }

    fn declare(&mut self, name: &str, id: Id, span: Span, ty: Ty, kind: VK, mutable: bool) -> usize {
        if self.names.iter().any(|(n, _)| n == name) {
            self.err_help("N0105", span, format!("`{name}` is already in use here"), "a second name for another value would hide the first one");
        }
        self.info.vars.push(Var { name: name.into(), ty, kind, mutable, scope: self.scopes });
        let v = self.info.vars.len() - 1;
        self.info.var.insert(id, v);
        self.names.push((name.into(), v));
        v
    }

    fn func(&mut self, f: &'a Func, self_ty: Option<&str>) {
        self.sig(f);
        let test = self.env.prog.tests.iter().any(|t| std::ptr::eq(t, f));
        if test {
            if let Some((_, s)) = f.needs.first() {
                self.err_help("N0401", *s, "a test cannot need a service", "use `provide` with a value made for the test, so the test gives the same answer everywhere");
            }
            for p in &f.params {
                if matches!(p.ty, Ty::Chan(_)) || p.mode != Mode::Read {
                    self.err("N0109", p.span, "a test's inputs are generated, so they are plain values");
                }
            }
            if let Some(e) = f.ensures.first() {
                self.err("N0108", e.span, "a test uses `assert`, not `ensures`");
            }
        }
        if f.name == "main" && self_ty.is_none() && !test {
            if !f.params.is_empty() || f.ret != Ty::Unit || !f.requires.is_empty() {
                self.err("N0109", f.name_span, "`main` takes nothing, returns nothing and requires nothing");
            }
            for (n, s) in &f.needs {
                if self.env.svcs.contains_key(n.as_str()) && !NATIVE.contains(&n.as_str()) {
                    self.err_help("N0401", *s, format!("nothing outside `main` provides `{n}`"), format!("use `provide {n} = ..` in the body"));
                }
            }
        }
        self.names.clear();
        self.needs = f.needs.iter().map(|n| (n.0.clone(), 0)).collect();
        self.used.clear();
        self.ret = f.ret.clone();
        self.proved = f.proved;
        (self.loops, self.scopes) = (0, 0);
        if let Some(t) = self_ty {
            self.declare("self", f.id, f.name_span, Ty::Named(t.into()), VK::MutRef, true);
        }
        for p in &f.params {
            let kind = match p.mode {
                Mode::Mut => VK::MutRef,
                Mode::Read if owned(&p.ty) => VK::Ref,
                _ => VK::Val,
            };
            self.declare(&p.name, p.id, p.span, p.ty.clone(), kind, p.mode == Mode::Mut);
        }
        self.ctx = Ctx::Contract;
        for e in &f.requires {
            self.want(e, &Ty::Bool);
        }
        self.ctx = Ctx::Ensures;
        let n = self.names.len();
        self.info.vars.push(Var { name: "result".into(), ty: f.ret.clone(), kind: VK::Val, mutable: false, scope: 0 });
        let r = self.info.vars.len() - 1;
        self.info.result.insert(f.id, r);
        if !self.names.iter().any(|n| n.0 == "result") {
            self.names.push(("result".into(), r));
        }
        for e in &f.ensures {
            self.want(e, &Ty::Bool);
        }
        self.names.truncate(n);
        self.ctx = Ctx::Code;
        self.block(&f.body);
        if f.ret != Ty::Unit && can_end(&f.body) {
            let end = Span { lo: f.body.span.hi.saturating_sub(1), ..f.body.span };
            self.err("N0107", end, format!("`{}` can end here without returning {}", f.name, f.ret));
        }
        for (n, s) in &f.needs {
            if !self.used.contains(n) && self.env.svcs.contains_key(n.as_str()) {
                self.errs.push(Diag::new("N0402", *s, format!("`{}` never uses `{n}`", f.name)).warn());
            }
        }
        if f.proved && !f.needs.is_empty() {
            self.err("N0502", f.needs[0].1, "a `proved` function cannot use services");
        }
    }

    fn block(&mut self, b: &'a Block) {
        let n = self.names.len();
        for s in &b.stmts {
            self.stmt(s);
        }
        self.names.truncate(n);
    }

    fn stmt(&mut self, s: &'a Stmt) {
        match &s.k {
            SK::Let { mutable, name, ty, init } => {
                if let Some(t) = ty {
                    self.valid(t, s.span, true);
                }
                let t = self.value(init, ty.as_ref());
                if t == Ty::Unit {
                    self.err("N0102", init.span, "this returns nothing, so there is nothing to name");
                }
                if let Some(n) = name {
                    self.declare(n, s.id, s.span, t, VK::Val, *mutable);
                }
            }
            SK::Assign { place, op, rhs } => {
                let t = self.expr(place, None);
                if op.is_some() {
                    self.expect(place.span, &t, &Ty::Int);
                    self.want(rhs, &Ty::Int);
                } else {
                    self.value(rhs, Some(&t));
                }
                self.changeable(place);
            }
            SK::Expr(e) => {
                let t = self.expr(e, None);
                if !matches!(e.k, EK::Call(..) | EK::Try(_)) {
                    self.err("N0109", e.span, "this has no effect");
                }
                if matches!(t, Ty::Result(..) | Ty::Option(_)) {
                    self.errs.push(Diag::new("N0301", e.span, format!("this {t} is ignored")).help("use `match` or `?`, or write `let _ = ..` to drop it on purpose"));
                }
            }
            SK::If { cond, then, els } => {
                self.want(cond, &Ty::Bool);
                self.block(then);
                if let Some(b) = els {
                    self.block(b);
                }
            }
            SK::While { cond, invs, body } => {
                self.want(cond, &Ty::Bool);
                self.contracts(invs);
                self.loops += 1;
                self.block(body);
                self.loops -= 1;
            }
            SK::Range { var, lo, hi, invs, body } => {
                self.want(lo, &Ty::Int);
                self.want(hi, &Ty::Int);
                let n = self.names.len();
                self.declare(var, s.id, s.span, Ty::Int, VK::Val, false);
                self.contracts(invs);
                self.loops += 1;
                self.block(body);
                self.loops -= 1;
                self.names.truncate(n);
            }
            SK::Each { var, list, body } => {
                let t = match self.expr(list, None) {
                    Ty::List(t) => *t,
                    Ty::Bad => Ty::Bad,
                    t => {
                        self.err_help("N0102", list.span, format!("cannot loop over {t}"), "`for` takes a list or a range `a..b`");
                        Ty::Bad
                    }
                };
                let n = self.names.len();
                let kind = if owned(&t) { VK::Ref } else { VK::Val };
                self.declare(var, s.id, s.span, t, kind, false);
                self.loops += 1;
                self.block(body);
                self.loops -= 1;
                self.names.truncate(n);
            }
            SK::Match { on, arms } => self.match_(on, arms),
            SK::Return(e) => {
                let ret = self.ret.clone();
                match e {
                    None if ret != Ty::Unit => self.err("N0102", s.span, format!("this function returns {ret}")),
                    None => {}
                    Some(e) if ret == Ty::Unit => self.err("N0102", e.span, "this function returns nothing"),
                    Some(e) => {
                        let t = self.expr(e, Some(&ret));
                        self.expect(e.span, &t, &ret);
                        if !returned_local(e, &self.info) {
                            self.hand_over(e, &t);
                        }
                    }
                }
            }
            SK::Break | SK::Continue => {
                if self.loops == 0 {
                    self.err("N0109", s.span, "this only makes sense in a loop");
                }
            }
            SK::Assert(e) => {
                self.want(e, &Ty::Bool);
            }
            SK::Prove(e) => self.contracts(std::slice::from_ref(e)),
            SK::Scope(b) => {
                if self.proved {
                    self.err("N0502", s.span, "a `proved` function cannot start tasks");
                }
                self.scopes += 1;
                let loops = std::mem::take(&mut self.loops);
                self.block(b);
                self.loops = loops;
                self.scopes -= 1;
            }
            SK::Spawn(e) => self.spawn(s, e),
            SK::Provide { svc, val, body } => {
                if self.proved {
                    self.err("N0502", s.span, "a `proved` function cannot use services");
                }
                let t = match &val.k {
                    EK::Mut(p) => {
                        let t = self.expr(p, None);
                        self.changeable(p);
                        self.info.ty[val.id] = t.clone();
                        t
                    }
                    _ => self.value(val, None),
                };
                if !self.env.svcs.contains_key(svc.as_str()) {
                    self.err("N0101", s.span, format!("no service is called `{svc}`"));
                } else if t != Ty::Bad && !self.env.prog.impls.iter().any(|i| i.svc == *svc && Ty::Named(i.ty.clone()) == t) {
                    self.err_help("N0102", val.span, format!("{t} does not implement `{svc}`"), format!("add `impl {svc} for ..`"));
                }
                self.needs.push((svc.clone(), self.scopes));
                self.block(body);
                self.needs.pop();
            }
        }
    }

    fn contracts(&mut self, es: &'a [Expr]) {
        self.ctx = Ctx::Contract;
        for e in es {
            self.want(e, &Ty::Bool);
        }
        self.ctx = Ctx::Code;
    }

    fn spawn(&mut self, s: &'a Stmt, e: &'a Expr) {
        if self.scopes == 0 {
            self.err_help("N0109", s.span, "a task needs a `scope` around it", "write `scope { spawn .. }`: the block waits for its tasks, so none is left behind");
        }
        let t = self.expr(e, None);
        let (EK::Call(_, args), Some(Callee::Fn(f))) = (&e.k, self.info.call.get(&e.id)) else {
            if t != Ty::Bad {
                self.err("N0109", e.span, "`spawn` takes a call to a function");
            }
            return;
        };
        let f = &self.env.prog.fns[*f];
        if f.ret != Ty::Unit {
            self.err_help("N0102", e.span, format!("the {} this returns would be lost", f.ret), "send it on a channel, or write it to a `mut` parameter");
        }
        for a in args {
            let p = if let EK::Mut(p) = &a.k { p } else { a };
            let borrowed = matches!(a.k, EK::Mut(_)) || owned(&self.info.ty[a.id]);
            if let (true, Some(v)) = (borrowed, p.root().and_then(|r| self.info.var.get(&r.id))) {
                let v = &self.info.vars[*v];
                if v.scope >= self.scopes {
                    let m = format!("`{}` ends before the task does", v.name);
                    self.err_help("N0403", a.span, m, "create it outside the `scope` block, or hand it over with `move` or `copy`");
                }
            }
        }
        for (n, sp) in &f.needs {
            if self.needs.iter().rev().find(|(m, _)| m == n).is_some_and(|(_, l)| *l >= self.scopes && self.scopes > 0) {
                self.err_help("N0403", e.span, format!("the task needs `{n}`, which ends before the task does"), "put `provide` outside the `scope` block");
            }
            let _ = sp;
        }
    }

    fn match_(&mut self, on: &'a Expr, arms: &'a [Arm]) {
        let t = self.expr(on, None);
        let Some(vars) = self.env.variants(&t) else {
            if t != Ty::Bad {
                self.err_help("N0102", on.span, format!("cannot match on {t}"), "`match` takes an enum, an Option or a Result; use `if` for other values");
            }
            for a in arms {
                self.block(&a.body);
            }
            return;
        };
        // A value made here is taken apart; a place is only looked at.
        let by_ref = on.is_place();
        let mut seen = HashSet::new();
        let mut rest = false;
        for a in arms {
            let n = self.names.len();
            if rest {
                self.err("N0104", a.span, "nothing reaches this arm");
            }
            match &a.variant {
                None => rest = true,
                Some(v) => match vars.iter().find(|x| x.0 == *v) {
                    None => self.err("N0101", a.span, format!("{t} has no variant `{v}`")),
                    Some((_, tys)) => {
                        if !seen.insert(v.as_str()) {
                            self.err("N0104", a.span, format!("`{v}` is handled twice"));
                        }
                        if tys.len() != a.binds.len() {
                            self.err("N0103", a.span, format!("`{v}` holds {} values, not {}", tys.len(), a.binds.len()));
                        }
                        for (b, t) in a.binds.iter().zip(tys) {
                            if let Some(n) = &b.name {
                                let kind = if by_ref && owned(t) { VK::Ref } else { VK::Val };
                                self.declare(n, b.id, b.span, t.clone(), kind, false);
                            }
                        }
                    }
                },
            }
            self.block(&a.body);
            self.names.truncate(n);
        }
        let missing: Vec<_> = vars.iter().filter(|v| !seen.contains(v.0.as_str())).map(|v| format!("`{}`", v.0)).collect();
        if !rest && !missing.is_empty() {
            self.err_help("N0104", on.span, format!("not handled: {}", missing.join(", ")), "add an arm for each, or `_ => ..` for all the others");
        }
    }

    fn expect(&mut self, span: Span, got: &Ty, want: &Ty) {
        if got != want && *got != Ty::Bad && *want != Ty::Bad {
            self.err("N0102", span, format!("expected {want}, found {got}"));
        }
    }

    /// Check `e` and require the type `t`; reading is enough.
    fn want(&mut self, e: &'a Expr, t: &Ty) {
        let got = self.expr(e, Some(t));
        self.expect(e.span, &got, t);
    }

    /// Check `e` as a value that its place keeps.
    fn value(&mut self, e: &'a Expr, want: Option<&Ty>) -> Ty {
        let t = self.expr(e, want);
        if let Some(w) = want {
            self.expect(e.span, &t, w);
        }
        self.hand_over(e, &t);
        want.cloned().filter(|w| *w != Ty::Bad).unwrap_or(t)
    }

    fn hand_over(&mut self, e: &Expr, t: &Ty) {
        if e.is_place() && owned(t) && !self.info.unit_variant.contains_key(&e.id) {
            let at = Span { hi: e.span.lo, ..e.span };
            self.errs.push(
                Diag::new("N0201", e.span, format!("this {t} owns memory, so say whether to move or copy it"))
                    .help("`move x` gives it away, `copy x` makes a second one")
                    .fix(at, "copy "),
            );
        }
    }

    fn changeable(&mut self, p: &Expr) {
        let Some(r) = p.root() else {
            return self.err("N0203", p.span, "only a variable, a field or an element can be changed");
        };
        if let Some(v) = self.info.var.get(&r.id) {
            let v = &self.info.vars[*v];
            if !v.mutable {
                let (n, k) = (v.name.clone(), v.kind);
                self.err_help("N0203", p.span, format!("`{n}` cannot be changed"), if k == VK::Val { "declare it with `var`" } else { "make the parameter `mut`" });
            }
        }
        let mut q = p;
        while let EK::Field(b, _) | EK::Index(b, _) = &q.k {
            if matches!((&q.k, &self.info.ty[b.id]), (EK::Index(..), Ty::Str)) {
                self.err("N0203", p.span, "the bytes of a str cannot be changed; build a new one");
            }
            q = b;
        }
    }

    fn expr(&mut self, e: &'a Expr, want: Option<&Ty>) -> Ty {
        let t = self.expr_(e, want);
        self.info.ty[e.id] = t.clone();
        t
    }

    fn only_code(&mut self, e: &Expr, what: &str) {
        if self.ctx != Ctx::Code {
            self.err("N0108", e.span, format!("{what} is not allowed in a contract"));
        }
    }

    fn expr_(&mut self, e: &'a Expr, want: Option<&Ty>) -> Ty {
        match &e.k {
            EK::Int(n) => {
                if *n > i64::MAX as i128 {
                    self.err("N0001", e.span, "this number does not fit in 64 bits");
                }
                Ty::Int
            }
            EK::Bool(_) => Ty::Bool,
            EK::Str(parts) => {
                for p in parts {
                    if let StrPart::Expr(x) = p {
                        self.only_code(e, "text with `{..}`");
                        let t = self.expr(x, None);
                        if matches!(t, Ty::Chan(_) | Ty::Unit) {
                            self.err("N0102", x.span, format!("{t} cannot be shown as text"));
                        }
                    }
                }
                Ty::Str
            }
            EK::Name(n) => self.name(e, n, want),
            EK::Field(b, f) => {
                if let EK::Name(n) = &b.k {
                    if !self.names.iter().any(|x| x.0 == *n) && self.env.types.contains_key(n.as_str()) {
                        let t = Ty::Named(n.clone());
                        return self.unit_variant(e, &t, f);
                    }
                }
                let t = self.expr(b, None);
                if t == Ty::Bad {
                    return t;
                }
                match self.env.fields(&t).and_then(|x| x.iter().find(|x| x.0 == *f)) {
                    Some(x) => x.1.clone(),
                    None => {
                        let help = match self.env.fields(&t) {
                            Some(x) => format!("its fields are {}", x.iter().map(|x| x.0.as_str()).collect::<Vec<_>>().join(", ")),
                            None => "only a struct has fields".into(),
                        };
                        self.err_help("N0101", e.span, format!("{t} has no field `{f}`"), help);
                        Ty::Bad
                    }
                }
            }
            EK::Index(b, i) => {
                let t = self.expr(b, None);
                self.want(i, &Ty::Int);
                match t {
                    Ty::List(t) => *t,
                    Ty::Str => Ty::Int,
                    Ty::Bad => Ty::Bad,
                    t => {
                        self.err("N0102", e.span, format!("{t} has no elements"));
                        Ty::Bad
                    }
                }
            }
            EK::Call(f, args) => self.call(e, f, args, want),
            EK::Neg(x) => {
                if let EK::Int(n) = x.k {
                    if n <= 1 << 63 {
                        self.info.ty[x.id] = Ty::Int;
                        return Ty::Int;
                    }
                }
                self.want(x, &Ty::Int);
                Ty::Int
            }
            EK::Not(x) => {
                self.want(x, &Ty::Bool);
                Ty::Bool
            }
            EK::Bin(op, a, b) => match op {
                Op::And | Op::Or | Op::Implies => {
                    self.want(a, &Ty::Bool);
                    self.want(b, &Ty::Bool);
                    Ty::Bool
                }
                Op::Eq | Op::Ne => {
                    // `x == None`: take the type from the side that knows it.
                    let bare = |e: &Expr| matches!(&e.k, EK::Name(n) if n == "None") || matches!(&e.k, EK::List(l) if l.is_empty()) || matches!(&e.k, EK::Call(f, _) if matches!(&f.k, EK::Name(n) if ["Some", "Ok", "Err"].contains(&n.as_str())));
                    let (a, b) = if bare(a) { (b, a) } else { (a, b) };
                    let t = self.expr(a, None);
                    self.want(b, &t);
                    if matches!(t, Ty::Chan(_) | Ty::Unit) {
                        self.err("N0102", e.span, format!("{t} cannot be compared"));
                    }
                    Ty::Bool
                }
                Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                    let t = self.expr(a, None);
                    self.want(b, &t);
                    if !matches!(t, Ty::Int | Ty::Str | Ty::Bad) {
                        self.err("N0102", e.span, format!("{t} has no order"));
                    }
                    Ty::Bool
                }
                _ => {
                    let t = self.expr(a, None);
                    if t == Ty::Str && *op == Op::Add {
                        self.expr(b, None);
                        self.err_help("N0102", e.span, "`+` adds integers", "join text with \"{a}{b}\"");
                        return Ty::Bad;
                    }
                    self.expect(a.span, &t, &Ty::Int);
                    self.want(b, &Ty::Int);
                    Ty::Int
                }
            },
            EK::Struct(n, fs) => {
                self.only_code(e, "a new value");
                let t = Ty::Named(n.clone());
                let Some(def) = self.env.fields(&t) else {
                    for (_, x) in fs {
                        self.expr(x, None);
                    }
                    self.err("N0101", e.span, format!("no struct is called `{n}`"));
                    return Ty::Bad;
                };
                self.twice(fs.iter().map(|f| (f.0.as_str(), f.1.span)));
                for (f, x) in fs {
                    match def.iter().find(|d| d.0 == *f) {
                        Some(d) => {
                            self.value(x, Some(&d.1));
                        }
                        None => {
                            self.expr(x, None);
                            self.err("N0101", x.span, format!("`{n}` has no field `{f}`"));
                        }
                    }
                }
                let missing: Vec<_> = def.iter().filter(|d| !fs.iter().any(|f| f.0 == d.0)).map(|d| d.0.as_str()).collect();
                if !missing.is_empty() {
                    self.err("N0103", e.span, format!("missing: {}", missing.join(", ")));
                }
                t
            }
            EK::List(xs) => {
                self.only_code(e, "a new value");
                let mut t = match want {
                    Some(Ty::List(t)) => Some((**t).clone()),
                    _ => None,
                };
                for x in xs {
                    let got = self.value(x, t.as_ref());
                    t.get_or_insert(got);
                }
                match t {
                    Some(Ty::Bad) | Some(Ty::Unit) => Ty::Bad,
                    Some(t) => Ty::List(Box::new(t)),
                    None => {
                        self.err_help("N0102", e.span, "the type of this empty list is not known here", "name it, as in `let xs: [int] = []`");
                        Ty::Bad
                    }
                }
            }
            EK::Chan(t, cap) => {
                self.only_code(e, "a channel");
                if self.proved {
                    self.err("N0502", e.span, "a `proved` function cannot use channels");
                }
                self.valid(t, e.span, false);
                self.want(cap, &Ty::Int);
                Ty::Chan(Box::new(t.clone()))
            }
            EK::Move(x) => {
                self.only_code(e, "`move`");
                let t = self.expr(x, want);
                if owned(&t) {
                    let ok = matches!(x.k, EK::Name(_)) && self.info.var.get(&x.id).is_some_and(|v| self.info.vars[*v].kind == VK::Val);
                    if !ok {
                        self.err_help("N0206", x.span, "only a whole local or a `move` parameter can be moved", "use `copy`, or `take(mut place)`, which leaves an empty value behind");
                    }
                }
                t
            }
            EK::Copy(x) => {
                self.only_code(e, "`copy`");
                let t = self.expr(x, want);
                if matches!(t, Ty::Chan(_)) {
                    self.err("N0102", e.span, "a channel cannot be copied; pass it as a parameter");
                }
                t
            }
            EK::Mut(x) => {
                self.expr(x, want);
                self.err("N0109", e.span, "`mut` belongs in front of an argument");
                Ty::Bad
            }
            EK::Old(x) => {
                if self.ctx != Ctx::Ensures || self.in_old {
                    self.err("N0108", e.span, "`old(..)` is the value at the start of the call, so it belongs in `ensures`");
                }
                self.in_old = true;
                let t = self.expr(x, None);
                self.in_old = false;
                if owned(&t) {
                    self.err_help("N0108", x.span, format!("`old` keeps an int or a bool, not {t}"), "for a list, compare `old(len(xs))`");
                    return Ty::Bad;
                }
                t
            }
            EK::Try(x) => {
                self.only_code(e, "`?`");
                match (self.expr(x, None), self.ret.clone()) {
                    (Ty::Result(a, b), Ty::Result(_, r)) if b == r => {
                        self.hand_over(x, &Ty::Result(a.clone(), b));
                        *a
                    }
                    (Ty::Option(a), Ty::Option(_)) => {
                        self.hand_over(x, &Ty::Option(a.clone()));
                        *a
                    }
                    (Ty::Bad, _) => Ty::Bad,
                    (t @ (Ty::Result(..) | Ty::Option(_)), r) => {
                        self.err("N0102", e.span, format!("`?` hands on the failure of {t}, but this function returns {r}"));
                        Ty::Bad
                    }
                    (t, _) => {
                        self.err("N0102", e.span, format!("`?` takes a Result or an Option, not {t}"));
                        Ty::Bad
                    }
                }
            }
        }
    }

    fn unit_variant(&mut self, e: &Expr, t: &Ty, name: &str) -> Ty {
        match self.env.variants(t).unwrap_or_default().iter().position(|v| v.0 == *name) {
            Some(i) => {
                if !self.env.variants(t).unwrap()[i].1.is_empty() {
                    self.err("N0103", e.span, format!("`{name}` needs its values"));
                }
                self.info.unit_variant.insert(e.id, i);
                t.clone()
            }
            None => {
                self.err("N0101", e.span, format!("{t} has no variant `{name}`"));
                Ty::Bad
            }
        }
    }

    /// `Red` was written for `Color.Red`; true if that explains it.
    fn bare_variant(&mut self, s: Span, n: &str) -> bool {
        let has = |t: &&TypeDef| matches!(&t.kind, TypeKind::Enum(v) if v.iter().any(|v| v.0 == n));
        let owners: Vec<_> = self.env.prog.types.iter().filter(has).map(|t| t.name.clone()).collect();
        let [t] = &owners[..] else { return false };
        let at = Span { hi: s.lo, ..s };
        self.errs.push(Diag::new("N0101", s, format!("`{n}` belongs to {t}")).help(format!("write `{t}.{n}`")).fix(at, format!("{t}.")));
        true
    }

    fn name(&mut self, e: &Expr, n: &str, want: Option<&Ty>) -> Ty {
        if let Some((_, v)) = self.names.iter().rev().find(|x| x.0 == n) {
            let v = *v;
            self.info.var.insert(e.id, v);
            let var = self.info.vars[v].clone();
            if self.ctx == Ctx::Ensures && !self.in_old && var.kind == VK::Val && owned(&var.ty) && n != "result" {
                self.err("N0108", e.span, format!("`{n}` may be gone when the function ends"));
            }
            if self.in_old && n == "result" {
                self.err("N0108", e.span, "there is no result yet at the start of the call");
            }
            return var.ty;
        }
        if n == "None" {
            return match want {
                Some(t @ Ty::Option(_)) => self.unit_variant(e, t, n),
                Some(t) if *t != Ty::Bad => {
                    self.err("N0102", e.span, format!("expected {t}, found `None`"));
                    Ty::Bad
                }
                _ => {
                    self.err_help("N0102", e.span, "the type of this `None` is not known here", "name it, as in `let x: Option[int] = None`");
                    Ty::Bad
                }
            };
        }
        if self.bare_variant(e.span, n) {
            return Ty::Bad;
        }
        let help = if self.env.fns.contains_key(n) || BUILTINS.contains(&n) {
            format!("`{n}` is a function; call it with `{n}(..)`")
        } else {
            match self.names.iter().map(|x| x.0.as_str()).filter(|m| near(m, n)).last() {
                Some(m) => format!("did you mean `{m}`?"),
                None => String::new(),
            }
        };
        self.err_help("N0101", e.span, format!("nothing here is called `{n}`"), help);
        Ty::Bad
    }

    /// Check arguments against parameters, mode included.
    fn args(&mut self, e: &Expr, what: &str, params: &[(Mode, Ty)], args: &'a [Expr]) {
        if params.len() != args.len() {
            self.err("N0103", e.span, format!("`{what}` takes {} arguments, not {}", params.len(), args.len()));
        }
        for (i, a) in args.iter().enumerate() {
            let Some((mode, ty)) = params.get(i) else {
                self.expr(a, None);
                continue;
            };
            self.arg(a, *mode, ty);
        }
    }

    fn arg(&mut self, a: &'a Expr, mode: Mode, ty: &Ty) -> Ty {
        let want = Some(ty).filter(|t| **t != Ty::Bad);
        match (mode, &a.k) {
            (Mode::Mut, EK::Mut(p)) => {
                let t = self.expr(p, want);
                self.expect(a.span, &t, ty);
                self.changeable(p);
                self.info.ty[a.id] = t.clone();
                t
            }
            (_, EK::Mut(p)) => {
                let t = self.expr(p, want);
                self.err("N0103", a.span, "this parameter is not `mut`");
                t
            }
            (Mode::Mut, _) => {
                let t = self.expr(a, want);
                let at = Span { hi: a.span.lo, ..a.span };
                self.errs.push(Diag::new("N0103", a.span, "the function may change this argument, so the call says `mut`").fix(at, "mut "));
                t
            }
            (Mode::Move, _) => self.value(a, want),
            (Mode::Read, _) => {
                let t = self.expr(a, want);
                self.expect(a.span, &t, ty);
                if let (EK::Move(x), true) = (&a.k, owned(&t)) {
                    let at = Span { hi: x.span.lo, ..a.span };
                    self.errs.push(Diag::new("N0103", a.span, "this parameter only reads, so there is nothing to move").fix(at, ""));
                }
                t
            }
        }
    }

    fn call(&mut self, e: &'a Expr, f: &'a Expr, args: &'a [Expr], want: Option<&Ty>) -> Ty {
        match &f.k {
            EK::Name(n) if ["Some", "Ok", "Err"].contains(&n.as_str()) => {
                self.only_code(e, "a new value");
                let t = match (n.as_str(), want) {
                    ("Some", Some(t @ Ty::Option(_))) | ("Ok" | "Err", Some(t @ Ty::Result(..))) => t.clone(),
                    ("Some", _) if args.len() == 1 => {
                        let t = self.value(&args[0], None);
                        self.info.call.insert(e.id, Callee::Variant(1));
                        return if t == Ty::Bad { t } else { Ty::Option(Box::new(t)) };
                    }
                    _ => {
                        for a in args {
                            self.expr(a, None);
                        }
                        self.err_help("N0102", e.span, format!("the type of this `{n}` is not known here"), "name it, as in `let r: Result[int, str] = Ok(1)`");
                        return Ty::Bad;
                    }
                };
                self.variant(e, &t, n, args)
            }
            EK::Name(n) => {
                if let Some(b) = BUILTINS.iter().find(|b| *b == n) {
                    self.info.call.insert(e.id, Callee::Builtin(b));
                    return self.builtin(e, b, args);
                }
                let Some(&i) = self.env.fns.get(n.as_str()) else {
                    for a in args {
                        self.expr(if let EK::Mut(p) = &a.k { p } else { a }, None);
                    }
                    if self.bare_variant(f.span, n) {
                        return Ty::Bad;
                    }
                    let help = match self.env.fns.keys().chain(BUILTINS.iter()).find(|m| near(m, n)) {
                        Some(m) => format!("did you mean `{m}`?"),
                        None => String::new(),
                    };
                    self.err_help("N0101", f.span, format!("no function is called `{n}`"), help);
                    return Ty::Bad;
                };
                self.only_code(e, "a call");
                self.info.call.insert(e.id, Callee::Fn(i));
                let g = &self.env.prog.fns[i];
                if n == "main" {
                    self.err("N0109", e.span, "`main` starts the program and cannot be called");
                }
                let ps: Vec<_> = g.params.iter().map(|p| (p.mode, p.ty.clone())).collect();
                self.args(e, n, &ps, args);
                for (s, _) in &g.needs {
                    self.use_service(s, e.span, n);
                }
                if self.proved && !g.proved {
                    self.err_help("N0502", e.span, format!("`{n}` is not `proved`"), format!("mark `{n}` as `proved` too, or take `proved` off this function"));
                }
                g.ret.clone()
            }
            EK::Field(b, m) => {
                let EK::Name(s) = &b.k else {
                    self.err_help("N0109", f.span, "this cannot be called", "functions are called as `f(x)`, not `x.f()`");
                    return Ty::Bad;
                };
                if self.env.types.contains_key(s.as_str()) {
                    self.only_code(e, "a new value");
                    return self.variant(e, &Ty::Named(s.clone()), m, args);
                }
                let Some(svc) = self.env.svcs.get(s.as_str()).copied() else {
                    for a in args {
                        self.expr(if let EK::Mut(p) = &a.k { p } else { a }, None);
                    }
                    if self.names.iter().any(|x| x.0 == *s) {
                        self.err_help("N0109", f.span, format!("`{s}` has no functions of its own"), format!("write `{m}({s}, ..)`"));
                    } else {
                        self.err("N0101", b.span, format!("no service or enum is called `{s}`"));
                    }
                    return Ty::Bad;
                };
                self.only_code(e, "a service");
                let Some(i) = svc.methods.iter().position(|x| x.name == *m) else {
                    self.err_help("N0101", f.span, format!("`{s}` has no function `{m}`"), format!("it has {}", svc.methods.iter().map(|m| m.name.as_str()).collect::<Vec<_>>().join(", ")));
                    return Ty::Bad;
                };
                self.info.call.insert(e.id, Callee::Svc(s.clone(), i));
                let g = &svc.methods[i];
                let ps: Vec<_> = g.params.iter().map(|p| (p.mode, p.ty.clone())).collect();
                self.args(e, m, &ps, args);
                self.use_service(s, e.span, &format!("{s}.{m}"));
                if self.proved {
                    self.err("N0502", e.span, "a `proved` function cannot use services");
                }
                g.ret.clone()
            }
            _ => {
                self.err("N0109", f.span, "this cannot be called");
                Ty::Bad
            }
        }
    }

    fn use_service(&mut self, s: &str, span: Span, by: &str) {
        self.used.insert(s.into());
        if !self.needs.iter().any(|n| n.0 == s) {
            self.err_help("N0401", span, format!("`{by}` needs `{s}`, which is not available here"), format!("add `needs {s}` to the signature, or use `provide {s} = ..`"));
        }
    }

    fn variant(&mut self, e: &'a Expr, t: &Ty, name: &str, args: &'a [Expr]) -> Ty {
        let vars = self.env.variants(t).unwrap_or_default();
        let Some(i) = vars.iter().position(|v| v.0 == *name) else {
            self.err("N0101", e.span, format!("{t} has no variant `{name}`"));
            return Ty::Bad;
        };
        self.info.call.insert(e.id, Callee::Variant(i));
        let ps: Vec<_> = vars[i].1.iter().map(|t| (Mode::Move, t.clone())).collect();
        self.args(e, name, &ps, args);
        t.clone()
    }

    fn builtin(&mut self, e: &Expr, name: &str, args: &'a [Expr]) -> Ty {
        use Mode::*;
        let pure = ["len", "is_some", "is_none", "is_ok", "is_err"];
        if !pure.contains(&name) {
            self.only_code(e, "this call");
        }
        if self.proved && ["send", "recv", "close"].contains(&name) {
            self.err("N0502", e.span, "a `proved` function cannot use channels");
        }
        let n = match name {
            "push" | "send" | "remove" | "split" => 2,
            "swap" | "slice" | "insert" => 3,
            _ => 1,
        };
        if args.len() != n {
            for a in args {
                self.expr(if let EK::Mut(p) = &a.k { p } else { a }, None);
            }
            self.err("N0103", e.span, format!("`{name}` takes {n} arguments, not {}", args.len()));
            return Ty::Bad;
        }
        let bad = Ty::Bad;
        let first = |c: &mut Self, mode| c.arg(&args[0], mode, &Ty::Bad);
        let wrong = |c: &mut Self, t: &Ty, want: &str| {
            if *t != Ty::Bad {
                c.err("N0102", args[0].span, format!("`{name}` takes {want}, not {t}"));
            }
            Ty::Bad
        };
        match name {
            "len" => match first(self, Read) {
                Ty::List(_) | Ty::Str | Ty::Bad => Ty::Int,
                t => wrong(self, &t, "a list or a str"),
            },
            "is_some" | "is_none" => match first(self, Read) {
                Ty::Option(_) | Ty::Bad => Ty::Bool,
                t => wrong(self, &t, "an Option"),
            },
            "is_ok" | "is_err" => match first(self, Read) {
                Ty::Result(..) | Ty::Bad => Ty::Bool,
                t => wrong(self, &t, "a Result"),
            },
            "take" => match first(self, Mut) {
                t @ (Ty::List(_) | Ty::Str | Ty::Option(_) | Ty::Bad) => t,
                t => wrong(self, &t, "a list, a str or an Option"),
            },
            "push" | "pop" | "swap" | "remove" | "insert" => {
                let t = match first(self, Mut) {
                    Ty::List(t) => *t,
                    t => wrong(self, &t, "a list"),
                };
                match name {
                    "push" => {
                        self.arg(&args[1], Move, &t);
                        Ty::Unit
                    }
                    "pop" => {
                        if t == Ty::Bad {
                            return t;
                        }
                        Ty::Option(Box::new(t))
                    }
                    "swap" => {
                        self.want(&args[1], &Ty::Int);
                        self.want(&args[2], &Ty::Int);
                        Ty::Unit
                    }
                    "insert" => {
                        self.want(&args[1], &Ty::Int);
                        self.arg(&args[2], Move, &t);
                        Ty::Unit
                    }
                    _ => {
                        self.want(&args[1], &Ty::Int);
                        t
                    }
                }
            }
            "send" | "recv" | "close" => {
                let t = match first(self, Read) {
                    Ty::Chan(t) => *t,
                    t => wrong(self, &t, "a channel"),
                };
                if name == "send" {
                    self.arg(&args[1], Move, &t);
                }
                match name {
                    "recv" if t != Ty::Bad => Ty::Option(Box::new(t)),
                    "recv" => bad,
                    _ => Ty::Unit,
                }
            }
            "split" => {
                self.want(&args[0], &Ty::Str);
                self.want(&args[1], &Ty::Str);
                Ty::List(Box::new(Ty::Str))
            }
            "slice" => {
                self.want(&args[0], &Ty::Str);
                self.want(&args[1], &Ty::Int);
                self.want(&args[2], &Ty::Int);
                Ty::Str
            }
            "trim" => {
                self.want(&args[0], &Ty::Str);
                Ty::Str
            }
            "parse_int" => {
                self.want(&args[0], &Ty::Str);
                Ty::Option(Box::new(Ty::Int))
            }
            _ => unreachable!(),
        }
    }
}

pub const BUILTINS: &[&str] = &[
    "len", "push", "pop", "insert", "remove", "swap", "take", "is_some", "is_none", "is_ok", "is_err", "send", "recv", "close", "split",
    "slice", "trim", "parse_int",
];

/// One edit apart.
fn near(a: &str, b: &str) -> bool {
    let (a, b) = if a.len() < b.len() { (b.as_bytes(), a.as_bytes()) } else { (a.as_bytes(), b.as_bytes()) };
    if a.len() - b.len() > 1 || b.len() < 3 {
        return false;
    }
    let i = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    a[(i + 1).min(a.len())..] == b[(i + usize::from(a.len() == b.len())).min(b.len())..]
}

/// Whether control can reach the end of the block.
pub fn can_end(b: &Block) -> bool {
    b.stmts.iter().all(|s| match &s.k {
        SK::Return(_) | SK::Break | SK::Continue => false,
        SK::Assert(e) => !matches!(e.k, EK::Bool(false)),
        SK::If { then, els: Some(e), .. } => can_end(then) || can_end(e),
        SK::Match { arms, .. } => arms.iter().any(|a| can_end(&a.body)),
        SK::While { cond, body, .. } => !matches!(cond.k, EK::Bool(true)) || has_break(body),
        SK::Scope(b) | SK::Provide { body: b, .. } => can_end(b),
        _ => true,
    })
}

fn has_break(b: &Block) -> bool {
    b.stmts.iter().any(|s| match &s.k {
        SK::Break => true,
        SK::If { then, els, .. } => has_break(then) || els.as_ref().is_some_and(has_break),
        SK::Match { arms, .. } => arms.iter().any(|a| has_break(&a.body)),
        SK::Scope(b) | SK::Provide { body: b, .. } => has_break(b),
        _ => false,
    })
}
