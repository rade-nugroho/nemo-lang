//! Ownership: every value has one owner, and nothing changes or disappears while it is in use.
//!
//! References exist only as parameters, loop variables and match bindings, so
//! they always end before their source does and need no lifetime names.

use crate::ast::*;
use crate::check::{owned, returned_local, Info, VK};
use crate::diag::{Diag, Span};
use std::collections::{BTreeSet, HashSet};

#[derive(Clone, Default)]
struct St {
    moved: BTreeSet<usize>,
    /// (variable, exclusive, who holds it)
    locks: BTreeSet<(usize, bool, usize)>,
}

/// `None` is a place that control never reaches.
type Flow = Option<St>;

fn join(a: Flow, b: Flow) -> Flow {
    match (a, b) {
        (Some(mut a), Some(b)) => {
            a.moved.extend(b.moved);
            a.locks.extend(b.locks);
            Some(a)
        }
        (a, b) => a.or(b),
    }
}

struct O<'a> {
    info: &'a Info,
    errs: Vec<Diag>,
    seen: HashSet<(&'static str, usize, usize, usize)>,
    st: Flow,
    /// (states at `break`, states at `continue`) of each open loop.
    loops: Vec<(Flow, Flow)>,
    scopes: Vec<usize>,
    holders: usize,
}

pub fn check(prog: &Program, info: &Info) -> Vec<Diag> {
    let mut o = O { info, errs: vec![], seen: HashSet::new(), st: None, loops: vec![], scopes: vec![], holders: 0 };
    let methods = prog.impls.iter().flat_map(|i| &i.methods);
    for f in prog.fns.iter().chain(&prog.tests).chain(methods) {
        o.st = Some(St::default());
        o.block(&f.body);
    }
    o.errs
}

/// The variable behind a place, or `None` for a computed value.
pub fn root_var(e: &Expr, info: &Info) -> Option<usize> {
    info.var.get(&e.root()?.id).copied()
}

impl<'a> O<'a> {
    fn err(&mut self, code: &'static str, span: Span, msg: String, help: &str) {
        if self.seen.insert((code, span.file, span.lo, span.hi)) {
            self.errs.push(Diag::new(code, span, msg).help(help));
        }
    }
    fn name(&self, v: usize) -> String {
        self.info.vars[v].name.clone()
    }
    fn hold(&mut self) -> usize {
        self.holders += 1;
        self.holders
    }
    fn lock(&mut self, v: usize, excl: bool, by: usize) {
        if let Some(st) = &mut self.st {
            st.locks.insert((v, excl, by));
        }
    }
    fn unlock(&mut self, by: usize) {
        if let Some(st) = &mut self.st {
            st.locks.retain(|l| l.2 != by);
        }
    }
    fn fresh(&mut self, id: Id) {
        if let (Some(st), Some(v)) = (&mut self.st, self.info.var.get(&id)) {
            st.moved.remove(v);
        }
    }

    fn used(&mut self, v: usize, span: Span) {
        let Some(st) = &self.st else { return };
        let (moved, locked) = (st.moved.contains(&v), st.locks.iter().any(|l| l.0 == v && l.1));
        if moved {
            self.err("N0202", span, format!("`{}` was moved away before this", self.name(v)), "use `copy` where it was moved, or give it a new value first");
        }
        if locked {
            self.err("N0205", span, format!("a task or a `provide` may be changing `{}`", self.name(v)), "use it after the block ends");
        }
    }

    fn changed(&mut self, v: usize, span: Span, how: &str) {
        let Some(st) = &self.st else { return };
        if st.locks.iter().any(|l| l.0 == v) {
            self.err("N0205", span, format!("`{}` is still in use here, so it cannot be {how}", self.name(v)), "a loop, a `match`, a `provide` or a running task refers to it; do this after it ends, or work on a `copy`");
        }
    }

    fn block(&mut self, b: &Block) {
        for s in &b.stmts {
            if self.st.is_none() {
                return;
            }
            self.stmt(s);
        }
    }

    fn looped(&mut self, head: &mut dyn FnMut(&mut Self), body: &Block) {
        let entry = self.st.clone();
        let mut start = entry.clone();
        // The second round sees what the first one moved or left running.
        for _ in 0..2 {
            self.st = start.clone();
            head(self);
            let after = self.st.clone();
            self.loops.push((after, None));
            self.block(body);
            let (brk, cont) = self.loops.pop().unwrap();
            let end = join(self.st.take(), cont);
            start = join(entry.clone(), end);
            self.st = brk;
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.k {
            SK::Let { init, .. } => {
                self.expr(init);
                self.fresh(s.id);
            }
            SK::Assign { place, op, rhs } => {
                self.expr(rhs);
                self.index_parts(place);
                if let Some(v) = root_var(place, self.info) {
                    let whole = matches!(place.k, EK::Name(_)) && op.is_none();
                    if !whole {
                        self.used(v, place.span);
                    }
                    self.changed(v, place.span, "changed");
                    if let (true, Some(st)) = (whole, &mut self.st) {
                        st.moved.remove(&v);
                    }
                }
            }
            SK::Expr(e) | SK::Assert(e) | SK::Prove(e) => self.expr(e),
            SK::If { cond, then, els } => {
                self.expr(cond);
                let at = self.st.clone();
                self.block(then);
                let a = std::mem::replace(&mut self.st, at);
                if let Some(b) = els {
                    self.block(b);
                }
                self.st = join(a, self.st.take());
            }
            SK::While { cond, invs, body } => {
                let mut head = |o: &mut Self| {
                    invs.iter().for_each(|i| o.expr(i));
                    o.expr(cond);
                };
                self.looped(&mut head, body);
            }
            SK::Range { lo, hi, invs, body, .. } => {
                self.expr(lo);
                self.expr(hi);
                self.looped(&mut |o| invs.iter().for_each(|i| o.expr(i)), body);
            }
            SK::Each { list, body, .. } => {
                self.expr(list);
                let by = self.hold();
                if let Some(v) = root_var(list, self.info) {
                    self.lock(v, false, by);
                }
                self.looped(&mut |o| o.fresh(s.id), body);
                self.unlock(by);
            }
            SK::Match { on, arms } => {
                self.expr(on);
                let by = self.hold();
                if let Some(v) = root_var(on, self.info) {
                    self.lock(v, false, by);
                }
                let at = self.st.clone();
                let mut out = None;
                for a in arms {
                    self.st = at.clone();
                    a.binds.iter().for_each(|b| self.fresh(b.id));
                    self.block(&a.body);
                    out = join(out, self.st.take());
                }
                self.st = out;
                self.unlock(by);
            }
            SK::Return(e) => {
                if let Some(e) = e {
                    if returned_local(e, self.info) {
                        self.moved(e);
                    } else {
                        self.expr(e);
                    }
                }
                self.st = None;
            }
            SK::Break => {
                let st = self.st.take();
                if let Some(l) = self.loops.last_mut() {
                    l.0 = join(l.0.take(), st);
                }
            }
            SK::Continue => {
                let st = self.st.take();
                if let Some(l) = self.loops.last_mut() {
                    l.1 = join(l.1.take(), st);
                }
            }
            SK::Scope(b) => {
                let by = self.hold();
                self.scopes.push(by);
                self.block(b);
                self.scopes.pop();
                self.unlock(by);
            }
            SK::Spawn(e) => {
                self.expr(e);
                let (EK::Call(_, args), Some(by)) = (&e.k, self.scopes.last().copied()) else { return };
                for a in args {
                    let (p, excl) = match &a.k {
                        EK::Mut(p) => (&**p, true),
                        _ => (a, false),
                    };
                    if excl || owned(&self.info.ty[a.id]) {
                        if let Some(v) = root_var(p, self.info) {
                            if excl {
                                self.changed(v, a.span, "changed");
                            }
                            self.lock(v, excl, by);
                        }
                    }
                }
            }
            SK::Provide { val, body, .. } => {
                self.expr(val);
                let by = self.hold();
                if let EK::Mut(p) = &val.k {
                    if let Some(v) = root_var(p, self.info) {
                        self.lock(v, true, by);
                    }
                }
                self.block(body);
                self.unlock(by);
            }
        }
    }

    fn moved(&mut self, e: &Expr) {
        let Some(v) = root_var(e, self.info) else { return self.expr(e) };
        self.used(v, e.span);
        if owned(&self.info.vars[v].ty) && self.info.vars[v].kind == VK::Val {
            self.changed(v, e.span, "moved");
            if let Some(st) = &mut self.st {
                st.moved.insert(v);
            }
        }
    }

    /// Index expressions inside a place.
    fn index_parts(&mut self, e: &Expr) {
        match &e.k {
            EK::Field(b, _) => self.index_parts(b),
            EK::Index(b, i) => {
                self.index_parts(b);
                self.expr(i);
                self.apart(&[b, i]);
            }
            _ => {}
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.k {
            EK::Int(_) | EK::Bool(_) => {}
            EK::Str(ps) => {
                for p in ps {
                    if let StrPart::Expr(x) = p {
                        self.expr(x);
                    }
                }
            }
            EK::Name(_) | EK::Field(..) | EK::Index(..) => {
                match root_var(e, self.info) {
                    Some(v) => {
                        self.index_parts(e);
                        self.used(v, e.span);
                    }
                    // A field or an element of a computed value.
                    None => match &e.k {
                        EK::Field(b, _) if !self.info.unit_variant.contains_key(&e.id) => self.expr(b),
                        EK::Index(b, i) => {
                            self.expr(b);
                            self.expr(i);
                        }
                        _ => {}
                    },
                }
            }
            EK::Call(_, args) => {
                for a in args {
                    self.expr(a);
                }
                let args: Vec<&Expr> = args.iter().collect();
                self.apart(&args);
            }
            EK::Bin(_, a, b) => {
                self.expr(a);
                // `&&` and `||` may skip the right side, moves included.
                let at = self.st.clone();
                self.expr(b);
                self.st = join(at, self.st.take());
                self.apart(&[a, b]);
            }
            EK::Neg(x) | EK::Not(x) | EK::Copy(x) | EK::Old(x) | EK::Try(x) | EK::Chan(_, x) => self.expr(x),
            EK::Struct(_, fs) => fs.iter().for_each(|f| self.expr(&f.1)),
            EK::List(xs) => xs.iter().for_each(|x| self.expr(x)),
            EK::Move(x) => self.moved(x),
            EK::Mut(x) => {
                self.expr(x);
                if let Some(v) = root_var(x, self.info) {
                    self.changed(v, x.span, "changed");
                }
            }
        }
    }

    /// Operands that refer to a variable must not meet one that changes or moves it.
    fn apart(&mut self, es: &[&Expr]) {
        for (i, a) in es.iter().enumerate() {
            let (p, excl) = match &a.k {
                EK::Mut(p) => (&**p, true),
                _ => (*a, false),
            };
            let Some(v) = root_var(p, self.info) else { continue };
            // Integers and bools are read right away; everything else is referred to.
            if !excl && matches!(p.k, EK::Name(_)) && !owned(&self.info.ty[p.id]) {
                continue;
            }
            for (j, b) in es.iter().enumerate() {
                if i == j || disjoint(a, b) {
                    continue;
                }
                let refers = |x: &Expr| root_var(x, self.info) == Some(v) && owned(&self.info.ty[x.id]);
                if self.touches(b, v) || (excl && refers(b)) {
                    let msg = format!("`{}` is used twice here, and one use changes or moves it", self.name(v));
                    self.err("N0204", b.span, msg, "evaluate one of them first and keep it in a `let`");
                }
            }
        }
    }

    /// Whether evaluating `e` changes or moves `v`.
    fn touches(&self, e: &Expr, v: usize) -> bool {
        let t = |x: &Expr| self.touches(x, v);
        match &e.k {
            EK::Int(_) | EK::Bool(_) | EK::Name(_) => false,
            EK::Str(ps) => ps.iter().any(|p| matches!(p, StrPart::Expr(x) if t(x))),
            EK::Field(b, _) => t(b),
            EK::Index(a, b) | EK::Bin(_, a, b) => t(a) || t(b),
            EK::Call(_, args) => args.iter().any(t),
            EK::Neg(x) | EK::Not(x) | EK::Copy(x) | EK::Old(x) | EK::Try(x) | EK::Chan(_, x) => t(x),
            EK::Struct(_, fs) => fs.iter().any(|f| t(&f.1)),
            EK::List(xs) => xs.iter().any(t),
            EK::Move(x) => root_var(x, self.info) == Some(v) && owned(&self.info.vars[v].ty),
            EK::Mut(x) => root_var(x, self.info) == Some(v) || t(x),
        }
    }
}

/// Two field paths, such as `mut p.x` and `mut p.y`, that part at some field.
/// shortcut: an element is never apart from another one; that would need the prover here.
fn disjoint(a: &Expr, b: &Expr) -> bool {
    fn path<'a>(e: &'a Expr, out: &mut Vec<&'a str>) -> bool {
        match &e.k {
            EK::Mut(x) => path(x, out),
            EK::Name(n) => {
                out.push(n);
                true
            }
            EK::Field(b, f) => path(b, out) && {
                out.push(f);
                true
            },
            _ => false,
        }
    }
    let (mut p, mut q) = (vec![], vec![]);
    path(a, &mut p) && path(b, &mut q) && p.iter().zip(&q).any(|(x, y)| x != y)
}

/// Variables that a block may change: assignments and `mut` arguments.
pub fn changes(b: &Block, info: &Info, out: &mut BTreeSet<usize>) {
    fn ex(e: &Expr, info: &Info, out: &mut BTreeSet<usize>) {
        match &e.k {
            EK::Int(_) | EK::Bool(_) | EK::Name(_) => {}
            EK::Str(ps) => ps.iter().for_each(|p| {
                if let StrPart::Expr(x) = p {
                    ex(x, info, out)
                }
            }),
            EK::Field(x, _) | EK::Neg(x) | EK::Not(x) | EK::Copy(x) | EK::Old(x) | EK::Try(x) | EK::Chan(_, x) => ex(x, info, out),
            EK::Index(a, b) | EK::Bin(_, a, b) => {
                ex(a, info, out);
                ex(b, info, out);
            }
            EK::Call(_, xs) | EK::List(xs) => xs.iter().for_each(|x| ex(x, info, out)),
            EK::Struct(_, fs) => fs.iter().for_each(|f| ex(&f.1, info, out)),
            EK::Mut(x) | EK::Move(x) => {
                out.extend(root_var(x, info));
                ex(x, info, out);
            }
        }
    }
    for s in &b.stmts {
        match &s.k {
            SK::Let { init: e, .. } | SK::Expr(e) | SK::Assert(e) | SK::Prove(e) | SK::Spawn(e) | SK::Return(Some(e)) => ex(e, info, out),
            SK::Return(None) | SK::Break | SK::Continue => {}
            SK::Assign { place, rhs, .. } => {
                out.extend(root_var(place, info));
                ex(place, info, out);
                ex(rhs, info, out);
            }
            SK::If { cond, then, els } => {
                ex(cond, info, out);
                changes(then, info, out);
                els.iter().for_each(|b| changes(b, info, out));
            }
            SK::While { cond, invs, body } => {
                ex(cond, info, out);
                invs.iter().for_each(|i| ex(i, info, out));
                changes(body, info, out);
            }
            SK::Range { lo, hi, invs, body, .. } => {
                ex(lo, info, out);
                ex(hi, info, out);
                invs.iter().for_each(|i| ex(i, info, out));
                changes(body, info, out);
            }
            SK::Each { list, body, .. } => {
                ex(list, info, out);
                changes(body, info, out);
            }
            SK::Match { on, arms } => {
                ex(on, info, out);
                arms.iter().for_each(|a| changes(&a.body, info, out));
            }
            SK::Scope(b) => changes(b, info, out),
            SK::Provide { val, body, .. } => {
                ex(val, info, out);
                changes(body, info, out);
            }
        }
    }
}

