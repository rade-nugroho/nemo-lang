//! Follows every path of a function with symbolic values and asks the solver
//! whether each check can ever fail. A check that cannot fail costs nothing at
//! run time; every other check stays in the program.

use crate::ast::*;
use crate::check::{Callee, Env, Info};
use crate::diag::{Diag, Source, Span};
use crate::own::{changes, root_var};
use crate::solve::{Lin, Solver, F};
use std::collections::{BTreeMap, BTreeSet, HashMap};

const INT: (i128, i128) = (i64::MIN as i128, i64::MAX as i128);
/// The runtime refuses longer lists.
const LEN: (i128, i128) = (0, 1 << 47);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum K {
    Overflow,
    DivZero,
    Index,
    /// An `assert`, a `prove` or an `ensures`.
    Hold,
    /// A loop invariant before the first round and after each one.
    Entry,
    Keep,
    /// The callee's n-th `requires`.
    Req(usize),
}

pub struct Check {
    pub span: Span,
    pub what: String,
    pub ok: bool,
    /// Fails every time control gets there.
    pub never: bool,
    /// Index into functions, then tests, then methods.
    pub func: usize,
    /// A `prove` statement.
    pub must: bool,
}

#[derive(Default)]
pub struct Proof {
    pub checks: BTreeMap<(Id, K), Check>,
}

impl Proof {
    pub fn ok(&self, id: Id, k: K) -> bool {
        self.checks.get(&(id, k)).is_some_and(|c| c.ok)
    }
}

/// A symbolic value. `usize` names a snapshot: equal names mean equal contents.
#[derive(Clone, Debug, PartialEq)]
enum S {
    Int(Lin),
    Bool(F),
    Rec(Vec<S>),
    Seq(Lin, usize),
    /// An enum: variant number and contents.
    Tag(Lin, usize),
    Other,
}

#[derive(Clone)]
struct Path {
    env: BTreeMap<usize, S>,
    facts: Vec<F>,
}

struct P<'a> {
    env: Env<'a>,
    info: &'a Info,
    srcs: &'a [Source],
    s: Solver,
    proof: Proof,
    /// Contents of snapshots already looked at.
    elems: HashMap<(usize, Lin), S>,
    parts: HashMap<(usize, usize, usize), S>,
    products: HashMap<(Lin, Lin), usize>,
    quotients: HashMap<(Lin, Lin), (usize, usize)>,
    same: HashMap<(usize, usize), usize>,
    /// Inside a contract, or looking again at a place: record no checks.
    quiet: bool,
    olds: BTreeMap<usize, S>,
    func: usize,
    cur: Option<&'a Func>,
    breaks: Vec<Vec<Path>>,
    conts: Vec<Vec<Path>>,
}

pub fn prove(prog: &Program, info: &Info, srcs: &[Source]) -> (Proof, Vec<Diag>) {
    let mut p = P {
        env: Env::new(prog),
        info,
        srcs,
        s: Solver::new(),
        proof: Proof::default(),
        elems: HashMap::new(),
        parts: HashMap::new(),
        products: HashMap::new(),
        quotients: HashMap::new(),
        same: HashMap::new(),
        quiet: false,
        olds: BTreeMap::new(),
        func: 0,
        cur: None,
        breaks: vec![],
        conts: vec![],
    };
    let methods = prog.impls.iter().flat_map(|i| &i.methods);
    for (i, f) in prog.fns.iter().chain(&prog.tests).chain(methods).enumerate() {
        p.func = i;
        p.function(f);
    }
    let mut errs = vec![];
    for ((_, k), c) in &p.proof.checks {
        let f = prog.fns.get(c.func);
        let is_test = (prog.fns.len()..prog.fns.len() + prog.tests.len()).contains(&c.func);
        if c.never && !is_test {
            errs.push(Diag::new("N0504", c.span, format!("this always fails: {} does not hold", c.what)));
        } else if !c.ok && (f.is_some_and(|f| f.proved) || c.must) {
            let help = match k {
                K::Entry => "the invariant must hold before the first round",
                K::Keep => "one round of the loop may break it; a second `invariant` often helps",
                K::Overflow => "bound the operands with `requires`, or with an `if`",
                _ => "add a `requires`, an `invariant` or an `if` that gives the prover this fact",
            };
            errs.push(Diag::new("N0501", c.span, format!("not proved: {}", c.what)).help(help));
        }
    }
    (p.proof, errs)
}

impl<'a> P<'a> {
    fn text(&self, s: Span) -> &'a str {
        &self.srcs[s.file].text[s.lo..s.hi]
    }
    fn var(&mut self, b: Option<(i128, i128)>) -> Lin {
        Lin::var(self.s.fresh(b))
    }

    /// An unknown value of type `t`.
    fn any(&mut self, t: &Ty) -> S {
        match t {
            Ty::Int => S::Int(self.var(Some(INT))),
            Ty::Bool => S::Bool(F::B(self.s.fresh(None), true)),
            Ty::Str | Ty::List(_) => {
                let l = self.var(Some(LEN));
                S::Seq(l, self.s.fresh(None))
            }
            Ty::Unit | Ty::Chan(_) | Ty::Bad => S::Other,
            _ => {
                if let Some(f) = self.env.fields(t) {
                    return S::Rec(f.iter().map(|f| self.any(&f.1)).collect());
                }
                let n = self.env.variants(t).map_or(1, |v| v.len()) as i128;
                let tag = self.var(Some((0, n - 1)));
                S::Tag(tag, self.s.fresh(None))
            }
        }
    }

    fn check(&mut self, p: &mut Path, id: Id, k: K, span: Span, goal: F, what: impl FnOnce(&Self) -> String) {
        if !self.quiet {
            let ok = self.s.proves(&p.facts, &goal);
            let literal_false = goal == F::False;
            let never = !ok && !literal_false && self.s.proves(&p.facts, &goal.not()) && !self.s.proves(&p.facts, &F::False);
            let (what, func) = (what(self), self.func);
            let c = self.proof.checks.entry((id, k)).or_insert(Check { span, what, ok: true, never: true, func, must: false });
            c.ok &= ok;
            c.never &= never;
            // Control only gets past the check if it held, proved or not.
            p.facts.push(goal);
        }
    }

    fn function(&mut self, f: &'a Func) {
        self.cur = Some(f);
        let mut p = Path { env: BTreeMap::new(), facts: vec![] };
        if let Some(v) = self.info.var.get(&f.id) {
            let s = self.any(&self.info.vars[*v].ty.clone());
            p.env.insert(*v, s);
        }
        for q in &f.params {
            let s = self.any(&q.ty);
            p.env.insert(self.info.var[&q.id], s);
        }
        self.olds = p.env.clone();
        for r in &f.requires {
            let g = self.contract(&mut p, r);
            p.facts.push(g);
        }
        let ends = self.block(&f.body, vec![p]);
        if f.ret == Ty::Unit {
            for p in ends {
                self.leave(p, S::Other);
            }
        }
    }

    /// Check `ensures` at a return.
    fn leave(&mut self, mut p: Path, result: S) {
        let f = self.cur.unwrap();
        p.env.insert(self.info.result[&f.id], result);
        for e in &f.ensures {
            let g = self.contract(&mut p, e);
            self.check(&mut p, e.id, K::Hold, e.span, g, |s| format!("ensures `{}`", s.text(e.span)));
        }
    }

    fn contract(&mut self, p: &mut Path, e: &'a Expr) -> F {
        let q = std::mem::replace(&mut self.quiet, true);
        let r = self.boolean(p, e);
        self.quiet = q;
        r
    }

    /// Keep what all paths agree on.
    fn merge(&mut self, ps: Vec<Path>) -> Path {
        let mut it = ps.into_iter();
        let mut a = it.next().unwrap();
        for b in it {
            let n = a.facts.iter().zip(&b.facts).take_while(|(x, y)| x == y).count();
            a.facts.truncate(n);
            for (v, s) in &mut a.env {
                if b.env.get(v) != Some(s) {
                    let t = self.info.vars[*v].ty.clone();
                    *s = self.any(&t);
                }
            }
        }
        a
    }

    fn havoc(&mut self, p: &mut Path, vars: &BTreeSet<usize>) {
        for v in vars {
            if p.env.contains_key(v) {
                let t = self.info.vars[*v].ty.clone();
                let s = self.any(&t);
                p.env.insert(*v, s);
            }
        }
    }

    fn block(&mut self, b: &'a Block, mut ps: Vec<Path>) -> Vec<Path> {
        for s in &b.stmts {
            // shortcut: beyond 32 paths only shared facts survive; a join that keeps `or`s would prove more.
            if ps.len() > 32 {
                ps = vec![self.merge(ps)];
            }
            ps = ps.into_iter().flat_map(|p| self.stmt(s, p)).collect();
        }
        ps
    }

    fn invariants(&mut self, p: &mut Path, invs: &'a [Expr], k: Option<K>) {
        for i in invs {
            let g = self.contract(p, i);
            match k {
                Some(k) => self.check(p, i.id, k, i.span, g, |s| format!("invariant `{}` {}", s.text(i.span), if k == K::Entry { "at the start" } else { "after each round" })),
                None => p.facts.push(g),
            }
        }
    }

    /// Run a loop body once from an arbitrary round; returns the paths that go round again.
    fn round(&mut self, body: &'a Block, p: Path) -> (Vec<Path>, Vec<Path>) {
        self.breaks.push(vec![]);
        self.conts.push(vec![]);
        let mut ends = self.block(body, vec![p]);
        ends.extend(self.conts.pop().unwrap());
        (ends, self.breaks.pop().unwrap())
    }

    fn stmt(&mut self, s: &'a Stmt, mut p: Path) -> Vec<Path> {
        match &s.k {
            SK::Let { init, .. } => {
                let v = self.expr(&mut p, init);
                if let Some(x) = self.info.var.get(&s.id) {
                    p.env.insert(*x, v);
                }
            }
            SK::Assign { place, op, rhs } => {
                let r = self.expr(&mut p, rhs);
                let old = self.expr(&mut p, place);
                let v = match op {
                    None => r,
                    Some(op) => self.arith(&mut p, *op, s.id, s.span, old, r),
                };
                self.set(&mut p, place, v);
            }
            SK::Expr(e) => {
                self.expr(&mut p, e);
            }
            SK::If { cond, then, els } => {
                let c = self.boolean(&mut p, cond);
                let mut q = p.clone();
                p.facts.push(c.clone());
                q.facts.push(c.not());
                let mut out = self.block(then, vec![p]);
                match els {
                    Some(b) => out.extend(self.block(b, vec![q])),
                    None => out.push(q),
                }
                return out;
            }
            SK::While { cond, invs, body } => {
                self.invariants(&mut p, invs, Some(K::Entry));
                let mut vars = BTreeSet::new();
                changes(body, self.info, &mut vars);
                let head = Stmt { id: s.id, span: s.span, k: SK::Expr(cond.clone()) };
                changes(&Block { stmts: vec![head], span: s.span }, self.info, &mut vars);
                self.havoc(&mut p, &vars);
                self.invariants(&mut p, invs, None);
                let c = self.boolean(&mut p, cond);
                let mut inside = p.clone();
                inside.facts.push(c.clone());
                p.facts.push(c.not());
                let (ends, mut out) = self.round(body, inside);
                for mut e in ends {
                    self.invariants(&mut e, invs, Some(K::Keep));
                }
                out.push(p);
                return out;
            }
            SK::Range { lo, hi, invs, body, .. } => {
                let i = self.info.var[&s.id];
                let lo = self.int(&mut p, lo);
                let hi = self.int(&mut p, hi);
                p.env.insert(i, S::Int(lo.clone()));
                self.invariants(&mut p, invs, Some(K::Entry));
                let mut vars = BTreeSet::new();
                changes(body, self.info, &mut vars);
                self.havoc(&mut p, &vars);
                let x = self.var(Some(INT));
                p.env.insert(i, S::Int(x.clone()));
                p.facts.push(F::le(&lo, &x));
                self.invariants(&mut p, invs, None);
                let mut inside = p.clone();
                inside.facts.push(F::lt(&x, &hi));
                // Afterwards the counter is `hi`, or still `lo` if there was no round.
                p.facts.push(F::Or(vec![F::eq(&x, &hi), F::And(vec![F::eq(&x, &lo), F::lt(&hi, &lo)])]));
                let (ends, mut out) = self.round(body, inside);
                for mut e in ends {
                    e.env.insert(i, x.add(&Lin::num(1)).map_or(S::Other, S::Int));
                    self.invariants(&mut e, invs, Some(K::Keep));
                }
                out.push(p);
                return out;
            }
            SK::Each { list, body, .. } => {
                self.expr(&mut p, list);
                let mut vars = BTreeSet::new();
                changes(body, self.info, &mut vars);
                self.havoc(&mut p, &vars);
                let v = self.info.var[&s.id];
                let x = self.any(&self.info.vars[v].ty.clone());
                let mut inside = p.clone();
                inside.env.insert(v, x);
                let (_, mut out) = self.round(body, inside);
                out.push(p);
                return out;
            }
            SK::Match { on, arms } => {
                let v = self.expr(&mut p, on);
                let vars = self.env.variants(&self.info.ty[on.id]).unwrap_or_default();
                let mut out = vec![];
                let mut others = vec![];
                for a in arms {
                    let mut q = p.clone();
                    if let S::Tag(tag, id) = &v {
                        if let Some(n) = a.variant.as_ref().and_then(|n| vars.iter().position(|v| v.0 == *n)) {
                            let is = F::eq(tag, &Lin::num(n as i128));
                            q.facts.push(is.clone());
                            others.push(is.not());
                            for (j, b) in a.binds.iter().enumerate() {
                                if let Some(x) = self.info.var.get(&b.id) {
                                    let s = self.part(*id, n, j, &vars[n].1[j]);
                                    q.env.insert(*x, s);
                                }
                            }
                        } else {
                            q.facts.extend(others.iter().cloned());
                        }
                    }
                    out.extend(self.block(&a.body, vec![q]));
                }
                return out;
            }
            SK::Return(e) => {
                let r = match e {
                    Some(e) => self.expr(&mut p, e),
                    None => S::Other,
                };
                self.leave(p, r);
                return vec![];
            }
            SK::Break => {
                self.breaks.last_mut().unwrap().push(p);
                return vec![];
            }
            SK::Continue => {
                self.conts.last_mut().unwrap().push(p);
                return vec![];
            }
            SK::Assert(e) => {
                let g = self.boolean(&mut p, e);
                self.check(&mut p, s.id, K::Hold, s.span, g, |s| format!("`{}`", s.text(e.span)));
            }
            SK::Prove(e) => {
                let g = self.contract(&mut p, e);
                self.check(&mut p, s.id, K::Hold, s.span, g, |s| format!("`{}`", s.text(e.span)));
                if let Some(c) = self.proof.checks.get_mut(&(s.id, K::Hold)) {
                    c.must = true;
                }
            }
            SK::Scope(b) => return self.block(b, vec![p]),
            SK::Spawn(e) => {
                // The task may still be running, so its `ensures` says nothing yet.
                if let EK::Call(_, args) = &e.k {
                    self.call(&mut p, e, args, false);
                }
            }
            SK::Provide { val, body, .. } => {
                if let EK::Mut(x) = &val.k {
                    self.expr(&mut p, x);
                    let v: BTreeSet<usize> = root_var(x, self.info).into_iter().collect();
                    let mut out = self.block(body, vec![p]);
                    out.iter_mut().for_each(|p| self.havoc(p, &v));
                    return out;
                }
                self.expr(&mut p, val);
                return self.block(body, vec![p]);
            }
        }
        vec![p]
    }

    fn part(&mut self, id: usize, variant: usize, j: usize, t: &Ty) -> S {
        if let Some(s) = self.parts.get(&(id, variant, j)) {
            return s.clone();
        }
        let s = self.any(t);
        self.parts.insert((id, variant, j), s.clone());
        s
    }

    fn int(&mut self, p: &mut Path, e: &'a Expr) -> Lin {
        match self.expr(p, e) {
            S::Int(l) => l,
            _ => self.var(Some(INT)),
        }
    }

    fn boolean(&mut self, p: &mut Path, e: &'a Expr) -> F {
        match self.expr(p, e) {
            S::Bool(f) => f,
            _ => F::Unknown,
        }
    }

    /// Store `v` in a place whose checks are already done.
    fn set(&mut self, p: &mut Path, e: &'a Expr, v: S) {
        match &e.k {
            EK::Name(_) => {
                if let Some(x) = self.info.var.get(&e.id) {
                    p.env.insert(*x, v);
                }
            }
            EK::Field(b, f) => {
                let i = self.env.fields(&self.info.ty[b.id]).and_then(|x| x.iter().position(|x| x.0 == *f));
                if let (S::Rec(mut r), Some(i)) = (self.peek(p, b), i) {
                    r[i] = v;
                    self.set(p, b, S::Rec(r));
                }
            }
            EK::Index(b, _) => {
                if let S::Seq(len, _) = self.peek(p, b) {
                    let id = self.s.fresh(None);
                    self.set(p, b, S::Seq(len, id));
                }
            }
            _ => {}
        }
    }

    fn peek(&mut self, p: &mut Path, e: &'a Expr) -> S {
        let q = std::mem::replace(&mut self.quiet, true);
        let r = self.expr(p, e);
        self.quiet = q;
        r
    }

    fn arith(&mut self, p: &mut Path, op: Op, id: Id, span: Span, a: S, b: S) -> S {
        let (S::Int(a), S::Int(b)) = (a, b) else { return S::Int(self.var(Some(INT))) };
        let zero = Lin::num(0);
        let r = match op {
            Op::Add => a.add(&b),
            Op::Sub => a.sub(&b),
            Op::Mul if b.c.is_empty() => a.scale(b.k),
            Op::Mul if a.c.is_empty() => b.scale(a.k),
            Op::Mul => {
                let key = if a <= b { (a, b) } else { (b, a) };
                let v = match self.products.get(&key) {
                    Some(v) => *v,
                    None => self.s.fresh(None),
                };
                let r = Lin::var(v);
                // The sign of a product, the most useful thing to know about it.
                let (x, y) = (&key.0, &key.1);
                let nonneg = |l: &Lin| F::le(&zero, l);
                p.facts.push(F::Or(vec![nonneg(x).not(), nonneg(y).not(), nonneg(&r)]));
                self.products.insert(key, v);
                Some(r)
            }
            _ => {
                self.check(p, id, K::DivZero, span, F::Or(vec![F::lt(&b, &zero), F::lt(&zero, &b)]), |s| format!("`{}` divides by something other than zero", s.text(span)));
                let (q, r) = match self.quotients.get(&(a.clone(), b.clone())) {
                    Some(x) => *x,
                    None => (self.s.fresh(None), self.s.fresh(None)),
                };
                self.quotients.insert((a.clone(), b.clone()), (q, r));
                let (q, r) = (Lin::var(q), Lin::var(r));
                let (neg_b, neg_r) = (b.scale(-1), r.scale(-1).unwrap());
                let mut known = vec![];
                if b.c.is_empty() {
                    if let Some(x) = q.scale(b.k).and_then(|x| x.add(&r)) {
                        known.push(F::eq(&a, &x));
                    }
                }
                // Division rounds toward zero: the remainder is smaller than the
                // divisor and has the sign of the dividend.
                if let Some(nb) = neg_b {
                    known.push(F::Or(vec![F::And(vec![F::lt(&zero, &b), F::lt(&r, &b), F::lt(&neg_r, &b)]), F::And(vec![F::lt(&b, &zero), F::lt(&r, &nb), F::lt(&neg_r, &nb)]), F::eq(&b, &zero)]));
                }
                known.push(F::Or(vec![
                    F::And(vec![F::le(&zero, &a), F::le(&zero, &r), F::le(&r, &a)]),
                    F::And(vec![F::le(&a, &zero), F::le(&r, &zero), F::le(&a, &r)]),
                ]));
                known.push(F::Or(vec![F::lt(&a, &zero), F::lt(&b, &zero), F::And(vec![F::le(&zero, &q), F::le(&q, &a)])]));
                // In a contract nothing has ruled out a zero divisor, and then
                // the result can be anything.
                match self.quiet && (b.k == 0 || !b.c.is_empty()) {
                    true => p.facts.push(F::Or(vec![F::eq(&b, &zero), F::And(known)])),
                    false => p.facts.append(&mut known),
                }
                Some(if op == Op::Div { q } else { r })
            }
        };
        let Some(r) = r else { return S::Int(self.var(Some(INT))) };
        if op != Op::Rem {
            let fits = F::And(vec![F::le(&Lin::num(INT.0), &r), F::le(&r, &Lin::num(INT.1))]);
            if self.quiet {
                // Contracts are about mathematical integers.
            } else {
                self.check(p, id, K::Overflow, span, fits, |s| format!("`{}` fits in 64 bits", s.text(span)));
            }
        }
        S::Int(r)
    }

    fn equal(&mut self, p: &mut Path, t: &Ty, a: S, b: S) -> F {
        match (a, b) {
            (S::Int(a), S::Int(b)) => F::eq(&a, &b),
            (S::Bool(a), S::Bool(b)) => F::Or(vec![F::And(vec![a.clone(), b.clone()]), F::And(vec![a.not(), b.not()])]),
            (S::Rec(a), S::Rec(b)) => {
                let ts: Vec<Ty> = self.env.fields(t).unwrap_or(&[]).iter().map(|f| f.1.clone()).collect();
                F::And(a.into_iter().zip(b).zip(ts).map(|((a, b), t)| self.equal(p, &t, a, b)).collect())
            }
            (S::Seq(_, i), S::Seq(_, j)) | (S::Tag(_, i), S::Tag(_, j)) if i == j => F::True,
            (S::Seq(l, i), S::Seq(m, j)) | (S::Tag(l, i), S::Tag(m, j)) => {
                // A variant without contents is known by its number alone.
                let bare = |l: &Lin| l.c.is_empty() && self.env.variants(t).and_then(|v| Some(v.get(l.k as usize)?.1.is_empty())).unwrap_or(false);
                if bare(&l) || bare(&m) {
                    return F::eq(&l, &m);
                }
                let key = (i.min(j), i.max(j));
                let v = match self.same.get(&key) {
                    Some(v) => *v,
                    None => self.s.fresh(None),
                };
                self.same.insert(key, v);
                p.facts.push(F::Or(vec![F::B(v, false), F::eq(&l, &m)]));
                F::B(v, true)
            }
            _ => F::Unknown,
        }
    }

    fn in_range(&mut self, p: &mut Path, id: Id, span: Span, i: &Lin, len: &Lin) {
        let g = F::And(vec![F::le(&Lin::num(0), i), F::lt(i, len)]);
        self.check(p, id, K::Index, span, g, |s| format!("the index in `{}` is in range", s.text(span)));
    }

    fn expr(&mut self, p: &mut Path, e: &'a Expr) -> S {
        match &e.k {
            EK::Int(n) => S::Int(Lin::num(*n)),
            EK::Bool(b) => S::Bool(if *b { F::True } else { F::False }),
            EK::Str(parts) => {
                let mut len = Some(0);
                for x in parts {
                    match x {
                        StrPart::Lit(s) => len = len.map(|l| l + s.len() as i128),
                        StrPart::Expr(x) => {
                            self.expr(p, x);
                            len = None;
                        }
                    }
                }
                let l = len.map_or_else(|| self.var(Some(LEN)), Lin::num);
                S::Seq(l, self.s.fresh(None))
            }
            EK::Name(_) | EK::Field(..) if self.info.unit_variant.contains_key(&e.id) => S::Tag(Lin::num(self.info.unit_variant[&e.id] as i128), self.s.fresh(None)),
            EK::Name(_) => match self.info.var.get(&e.id).and_then(|v| p.env.get(v)) {
                Some(s) => s.clone(),
                None => self.any(&self.info.ty[e.id].clone()),
            },
            EK::Field(b, f) => {
                let i = self.env.fields(&self.info.ty[b.id]).and_then(|x| x.iter().position(|x| x.0 == *f));
                match (self.expr(p, b), i) {
                    (S::Rec(r), Some(i)) => r[i].clone(),
                    _ => self.any(&self.info.ty[e.id].clone()),
                }
            }
            EK::Index(b, i) => {
                let l = self.expr(p, b);
                let i = self.int(p, i);
                let S::Seq(len, id) = l else { return self.any(&self.info.ty[e.id].clone()) };
                self.in_range(p, e.id, e.span, &i, &len);
                if let Some(s) = self.elems.get(&(id, i.clone())) {
                    return s.clone();
                }
                let s = if self.info.ty[b.id] == Ty::Str { S::Int(self.var(Some((0, 255)))) } else { self.any(&self.info.ty[e.id].clone()) };
                self.elems.insert((id, i), s.clone());
                s
            }
            EK::Call(_, args) => self.call(p, e, args, true),
            EK::Neg(x) => {
                if let EK::Int(n) = x.k {
                    return S::Int(Lin::num(-n));
                }
                let x = self.expr(p, x);
                self.arith(p, Op::Sub, e.id, e.span, S::Int(Lin::num(0)), x)
            }
            EK::Not(x) => S::Bool(self.boolean(p, x).not()),
            EK::Bin(op @ (Op::And | Op::Or | Op::Implies), a, b) => {
                let a = self.boolean(p, a);
                // The right side only runs if the left side did not decide.
                let guard = if *op == Op::Or { a.not() } else { a.clone() };
                let n = p.facts.len();
                p.facts.push(guard.clone());
                let before = p.env.clone();
                let b = self.boolean(p, b);
                let learned = p.facts.split_off(n + 1);
                p.facts.truncate(n);
                if !learned.is_empty() {
                    p.facts.push(F::Or(vec![guard.not(), F::And(learned)]));
                }
                let changed: BTreeSet<usize> = before.iter().filter(|(v, s)| p.env.get(v) != Some(s)).map(|(v, _)| *v).collect();
                self.havoc(p, &changed);
                S::Bool(match op {
                    Op::And => F::And(vec![a, b]),
                    Op::Or => F::Or(vec![a, b]),
                    _ => F::Or(vec![a.not(), b]),
                })
            }
            EK::Bin(op, a, b) => {
                let t = self.info.ty[a.id].clone();
                let a = self.expr(p, a);
                let b = self.expr(p, b);
                match op {
                    Op::Eq => S::Bool(self.equal(p, &t, a, b)),
                    Op::Ne => S::Bool(self.equal(p, &t, a, b).not()),
                    Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                        let (S::Int(a), S::Int(b)) = (a, b) else { return self.any(&Ty::Bool) };
                        S::Bool(match op {
                            Op::Lt => F::lt(&a, &b),
                            Op::Le => F::le(&a, &b),
                            Op::Gt => F::lt(&b, &a),
                            _ => F::le(&b, &a),
                        })
                    }
                    _ => self.arith(p, *op, e.id, e.span, a, b),
                }
            }
            EK::Struct(n, fs) => {
                let def = self.env.fields(&Ty::Named(n.clone())).unwrap_or(&[]);
                let mut out = vec![S::Other; def.len()];
                for (f, x) in fs {
                    let s = self.expr(p, x);
                    if let Some(i) = def.iter().position(|d| d.0 == *f) {
                        out[i] = s;
                    }
                }
                S::Rec(out)
            }
            EK::List(xs) => {
                let id = self.s.fresh(None);
                for (i, x) in xs.iter().enumerate() {
                    let s = self.expr(p, x);
                    self.elems.insert((id, Lin::num(i as i128)), s);
                }
                S::Seq(Lin::num(xs.len() as i128), id)
            }
            EK::Chan(_, x) => {
                self.expr(p, x);
                S::Other
            }
            EK::Move(x) | EK::Copy(x) | EK::Mut(x) => self.expr(p, x),
            EK::Old(x) => {
                let old = self.olds.clone();
                let now = std::mem::replace(&mut p.env, old);
                let s = self.expr(p, x);
                p.env = now;
                s
            }
            EK::Try(x) => {
                let v = self.expr(p, x);
                let t = self.info.ty[x.id].clone();
                // Result: Ok is 0. Option: Some is 1.
                let (good, bad) = if matches!(t, Ty::Option(_)) { (1, 0) } else { (0, 1) };
                let S::Tag(tag, id) = v else { return self.any(&self.info.ty[e.id].clone()) };
                if !self.quiet {
                    let mut out = p.clone();
                    out.facts.push(F::eq(&tag, &Lin::num(bad)));
                    let r = S::Tag(Lin::num(bad), self.s.fresh(None));
                    self.leave(out, r);
                }
                p.facts.push(F::eq(&tag, &Lin::num(good)));
                self.part(id, good as usize, 0, &self.info.ty[e.id].clone())
            }
        }
    }

    fn call(&mut self, p: &mut Path, e: &'a Expr, args: &'a [Expr], finished: bool) -> S {
        let vals: Vec<S> = args.iter().map(|a| self.expr(p, a)).collect();
        let ret = self.info.ty[e.id].clone();
        match self.info.call.get(&e.id) {
            Some(Callee::Variant(n)) => {
                let id = self.s.fresh(None);
                for (j, v) in vals.into_iter().enumerate() {
                    self.parts.insert((id, *n, j), v);
                }
                S::Tag(Lin::num(*n as i128), id)
            }
            Some(Callee::Builtin(b)) => self.builtin(p, e, b, args, vals),
            Some(Callee::Fn(i)) => {
                let f = &self.env.prog.fns[*i];
                let params: Vec<usize> = f.params.iter().map(|q| self.info.var[&q.id]).collect();
                let callee: BTreeMap<usize, S> = params.iter().copied().zip(vals).collect();
                let caller = std::mem::replace(&mut p.env, callee.clone());
                for (j, r) in f.requires.iter().enumerate() {
                    let g = self.contract(p, r);
                    self.check(p, e.id, K::Req(j), e.span, g, |s| format!("`{}` requires `{}`", f.name, s.text(r.span)));
                }
                p.env = caller;
                // What the callee may have changed.
                let mut after = callee.clone();
                for ((a, q), v) in args.iter().zip(&f.params).zip(&params) {
                    if let EK::Mut(x) = &a.k {
                        let s = self.any(&q.ty);
                        after.insert(*v, s.clone());
                        self.set(p, x, s);
                    }
                }
                let result = self.any(&ret);
                if finished {
                    after.insert(self.info.result[&f.id], result.clone());
                    let caller = std::mem::replace(&mut p.env, after);
                    let olds = std::mem::replace(&mut self.olds, callee);
                    for x in &f.ensures {
                        let g = self.contract(p, x);
                        p.facts.push(g);
                    }
                    self.olds = olds;
                    p.env = caller;
                }
                result
            }
            _ => {
                for a in args {
                    if let EK::Mut(x) = &a.k {
                        let s = self.any(&self.info.ty[x.id].clone());
                        self.set(p, x, s);
                    }
                }
                self.any(&ret)
            }
        }
    }

    fn builtin(&mut self, p: &mut Path, e: &'a Expr, name: &str, args: &'a [Expr], vals: Vec<S>) -> S {
        let ret = self.info.ty[e.id].clone();
        let place = match &args[0].k {
            EK::Mut(x) => Some(&**x),
            _ => None,
        };
        let num = |s: &S| match s {
            S::Int(l) => l.clone(),
            _ => Lin::default(),
        };
        let one = Lin::num(1);
        let zero = Lin::num(0);
        match (name, &vals[0]) {
            ("len", S::Seq(l, _)) => S::Int(l.clone()),
            ("is_some" | "is_err", S::Tag(t, _)) => S::Bool(F::eq(t, &one)),
            ("is_none" | "is_ok", S::Tag(t, _)) => S::Bool(F::eq(t, &zero)),
            ("take", v) => {
                let empty = match self.info.ty[e.id] {
                    Ty::Option(_) => S::Tag(zero, self.s.fresh(None)),
                    _ => S::Seq(zero, self.s.fresh(None)),
                };
                self.set(p, place.unwrap(), empty);
                v.clone()
            }
            ("push" | "pop" | "insert" | "remove" | "swap", S::Seq(len, id)) => {
                let new = self.s.fresh(None);
                let mut result = self.any(&ret);
                let len2 = match name {
                    "push" => len.add(&one),
                    "insert" => {
                        // Inserting right after the last element is fine.
                        self.in_range(p, e.id, e.span, &num(&vals[1]), &len.add(&one).unwrap_or_default());
                        len.add(&one)
                    }
                    "remove" => {
                        self.in_range(p, e.id, e.span, &num(&vals[1]), len);
                        if let Some(s) = self.elems.get(&(*id, num(&vals[1]))) {
                            result = s.clone();
                        }
                        len.sub(&one)
                    }
                    "swap" => {
                        for i in &vals[1..] {
                            let g = F::And(vec![F::le(&zero, &num(i)), F::lt(&num(i), len)]);
                            self.check(p, e.id, K::Index, e.span, g, |s| format!("both indexes in `{}` are in range", s.text(e.span)));
                        }
                        Some(len.clone())
                    }
                    _ => {
                        let l = self.var(Some(LEN));
                        if let S::Tag(t, _) = &result {
                            let some = vec![F::eq(t, &one), F::le(&one, len), len.sub(&one).map_or(F::Unknown, |m| F::eq(&l, &m))];
                            p.facts.push(F::Or(vec![F::And(some), F::And(vec![F::eq(t, &zero), F::eq(len, &zero), F::eq(&l, &zero)])]));
                        }
                        Some(l)
                    }
                };
                let len2 = len2.unwrap_or_else(|| self.var(Some(LEN)));
                self.set(p, place.unwrap(), S::Seq(len2, new));
                result
            }
            ("slice", S::Seq(len, _)) => {
                let (lo, hi) = (num(&vals[1]), num(&vals[2]));
                let g = F::And(vec![F::le(&zero, &lo), F::le(&lo, &hi), F::le(&hi, len)]);
                self.check(p, e.id, K::Index, e.span, g, |s| format!("the range in `{}` is inside the str", s.text(e.span)));
                match hi.sub(&lo) {
                    Some(l) => S::Seq(l, self.s.fresh(None)),
                    None => self.any(&ret),
                }
            }
            ("trim", S::Seq(len, _)) => {
                let l = self.var(Some(LEN));
                p.facts.push(F::le(&l, len));
                S::Seq(l, self.s.fresh(None))
            }
            _ => {
                if let Some(x) = place {
                    let s = self.any(&self.info.ty[x.id].clone());
                    self.set(p, x, s);
                }
                self.any(&ret)
            }
        }
    }
}
