//! Emits C. Every subexpression gets a name, so C's free evaluation order never shows.
//!
//! A moved-from variable is set to zero, and dropping a zero value does
//! nothing, so each value is freed exactly once on every path.

use crate::ast::*;
use crate::check::{owned, returned_local, Callee, Env, Info, NATIVE, VK};
use crate::diag::{Source, Span};
use crate::own::root_var;
use crate::prove::{Proof, K};
use std::collections::HashMap;
use std::fmt::Write;

const RUNTIME: &str = include_str!("runtime.c");
const NATIVE_C: &str = include_str!("native.c");

enum Clean {
    Drop(Ty, String),
    Join(String, String),
}

struct G<'a> {
    env: Env<'a>,
    info: &'a Info,
    proof: &'a Proof,
    srcs: &'a [Source],
    /// Keep the checks that were proved, to test the prover itself.
    keep: bool,
    types: Vec<Ty>,
    ids: HashMap<Ty, String>,
    out: String,
    /// Task bodies, written before the functions that start them.
    tasks: String,
    n: usize,
    clean: Vec<Clean>,
    /// (cleanups open at the loop, its number)
    loops: Vec<(usize, usize)>,
    /// C text of callee parameters while a `requires` is checked in the caller.
    alias: HashMap<usize, String>,
    f: Option<&'a Func>,
}

macro_rules! w {
    ($g:expr, $($a:tt)*) => { writeln!($g.out, $($a)*).unwrap() };
}

struct Arg {
    /// The value as a contract sees it.
    seen: String,
    /// What the call passes.
    pass: String,
}

pub fn generate<'a>(prog: &'a Program, info: &'a Info, proof: &'a Proof, srcs: &'a [Source], tests: bool, keep: bool) -> String {
    let mut g = G {
        env: Env::new(prog),
        info,
        proof,
        srcs,
        keep,
        types: vec![],
        ids: HashMap::new(),
        out: String::new(),
        tasks: String::new(),
        n: 0,
        clean: vec![],
        loops: vec![],
        alias: HashMap::new(),
        f: None,
    };
    let strs = Ty::List(Box::new(Ty::Str));
    let natives = [
        ("NM_Option_str", Ty::Option(Box::new(Ty::Str))),
        ("NM_Result_str", Ty::Result(Box::new(Ty::Str), Box::new(Ty::Str))),
        ("NM_Result_unit", Ty::Result(Box::new(Ty::Unit), Box::new(Ty::Str))),
        ("NM_List_str", strs),
    ];
    for t in &prog.types {
        g.ty(&Ty::Named(t.name.clone()));
    }
    for (_, t) in &natives {
        g.ty(t);
    }
    // Function bodies first: they find out which types exist.
    let mut protos = String::new();
    for s in &prog.services {
        write!(protos, "typedef struct {{ void *self; pthread_mutex_t *mu; ").unwrap();
        for (i, m) in s.methods.iter().enumerate() {
            let ps = g.params(m, false);
            write!(protos, "{} (*m{i})(void *{ps}); ", g.ty(&m.ret)).unwrap();
        }
        writeln!(protos, "}} S_{};", s.name).unwrap();
    }
    let mut bodies = String::new();
    let mut add = |g: &mut G<'a>, f: &'a Func, name: String, first: Option<(&str, usize)>| {
        let head = match first {
            Some(_) => format!("static {} {name}(void *self_{})", g.ty(&f.ret), g.params(f, true)),
            None => {
                let ps = g.params(f, true);
                format!("static {} {name}({})", g.ty(&f.ret), if ps.is_empty() { "void" } else { &ps[2..] })
            }
        };
        writeln!(protos, "{head};").unwrap();
        g.function(f, first);
        let body = std::mem::take(&mut g.out);
        bodies += &std::mem::take(&mut g.tasks);
        writeln!(bodies, "{head} {{\n{body}}}").unwrap();
    };
    for f in &prog.fns {
        add(&mut g, f, format!("f_{}", f.name), None);
    }
    for i in &prog.impls {
        for m in &i.methods {
            add(&mut g, m, format!("m_{}_{}_{}", i.svc, i.ty, m.name), Some((&i.ty, info.var[&m.id])));
        }
    }
    if tests {
        for (i, f) in prog.tests.iter().enumerate() {
            add(&mut g, f, format!("t_{i}"), None);
        }
    }
    g.out = String::from(RUNTIME);
    g.type_code();
    for (n, t) in &natives {
        let t = g.ty(t);
        w!(g, "#define {n} {t}\n#define push_{n} push_{t}");
    }
    g.out += NATIVE_C;
    g.out += &protos;
    for s in prog.services.iter().filter(|s| NATIVE.contains(&s.name.as_str())) {
        let ms: Vec<_> = s.methods.iter().map(|m| format!("nat_{}_{}", s.name, m.name)).collect();
        w!(g, "static const S_{0} native_{0} = {{0, 0, {1}}};", s.name, ms.join(", "));
    }
    g.out += &bodies;
    if tests {
        g.test_main();
    } else {
        let main = prog.fns.iter().find(|f| f.name == "main").expect("checked by the caller");
        let needs: Vec<_> = main.needs.iter().map(|n| format!("&native_{}", n.0)).collect();
        w!(g, "int main(int argc, char **argv) {{\nnm_argc = argc; nm_argv = argv;\nnm_guard_stack();\nf_main({});\nreturn fflush(stdout) ? 1 : 0;\n}}", needs.join(", "));
    }
    g.out
}

/// A C string literal.
fn cstr(s: &str) -> String {
    let mut o = String::from("\"");
    for b in s.bytes() {
        match b {
            b'"' | b'\\' => {
                o.push('\\');
                o.push(b as char);
            }
            // `??` could start a trigraph.
            32..=126 if b != b'?' => o.push(b as char),
            _ => write!(o, "\\{b:03o}").unwrap(),
        }
    }
    o + "\""
}

impl<'a> G<'a> {
    // ---- types

    /// The C name of a type, registering it on first use.
    fn ty(&mut self, t: &Ty) -> String {
        match t {
            Ty::Int => return "int64_t".into(),
            Ty::Bool => return "bool".into(),
            Ty::Unit | Ty::Bad => return "nm_unit".into(),
            Ty::Str => return "nm_str".into(),
            Ty::Chan(e) => {
                self.ty(e);
                return "nm_chan_ptr".into();
            }
            _ => {}
        }
        if let Some(n) = self.ids.get(t) {
            return n.clone();
        }
        let n = match t {
            Ty::Named(n) => format!("T_{n}"),
            _ => format!("t{}", self.ids.len()),
        };
        self.ids.insert(t.clone(), n.clone());
        if let Ty::List(e) = t {
            self.ty(e);
        }
        for p in self.env.inline_parts(t) {
            self.ty(&p);
        }
        // Parts were registered first, so this order defines them first too.
        self.types.push(t.clone());
        n
    }

    fn type_code(&mut self) {
        let types = self.types.clone();
        w!(self, "typedef nm_chan *nm_chan_ptr;");
        w!(self, "static inline nm_chan_ptr mv_nm_chan_ptr(nm_chan_ptr *p) {{ nm_chan_ptr v = *p; *p = 0; return v; }}");
        w!(self, "static inline void drop_nm_chan_ptr(nm_chan_ptr *p) {{ nm_chan_free(*p); }}");
        for t in &types {
            let n = self.ty(t);
            w!(self, "typedef struct {n} {n}; // {t}");
        }
        for t in &types {
            let n = self.ty(t);
            if let Ty::List(e) = t {
                let e = self.ty(e);
                w!(self, "struct {n} {{ {e} *data; int64_t len, cap; }};");
            }
        }
        let mut done = std::collections::HashSet::new();
        for t in &types {
            self.define(t, &mut done);
        }
        for t in &types {
            let n = self.ty(t);
            w!(self, "static void drop_{n}({n} *x); static {n} copy_{n}(const {n} *x); static bool eq_{n}(const {n} *a, const {n} *b); static void show_{n}(nm_str *b, const {n} *x); static {n} gen_{n}(void);");
            w!(self, "static inline {n} mv_{n}({n} *p) {{ {n} v = *p; *p = ({n}){{0}}; return v; }}");
        }
        for t in &types {
            self.type_fns(t);
        }
    }

    fn define(&mut self, t: &Ty, done: &mut std::collections::HashSet<Ty>) {
        if matches!(t, Ty::List(_)) || !self.ids.contains_key(t) || !done.insert(t.clone()) {
            return;
        }
        for p in self.env.inline_parts(t) {
            self.define(&p, done);
        }
        let n = self.ty(t);
        if let Some(f) = self.env.fields(t) {
            let f: String = f.iter().map(|f| format!("{} f_{}; ", self.ty(&f.1), f.0)).collect();
            w!(self, "struct {n} {{ {}}};", if f.is_empty() { "char none; " } else { &f });
        } else {
            let mut u = String::new();
            for (i, (_, ts)) in self.env.variants(t).unwrap().iter().enumerate() {
                if !ts.is_empty() {
                    let f: String = ts.iter().enumerate().map(|(j, t)| format!("{} f{j}; ", self.ty(t))).collect();
                    write!(u, "struct {{ {f}}} v{i}; ").unwrap();
                }
            }
            let u = if u.is_empty() { u } else { format!("union {{ {u}}} u; ") };
            w!(self, "struct {n} {{ int32_t tag; {u}}};");
        }
    }

    fn type_fns(&mut self, t: &Ty) {
        let n = self.ty(t);
        // (guard, C field, type, label) of everything stored directly inside.
        if let Ty::List(e) = t {
            let (c, own) = (self.ty(e), owned(e));
            let each = |s: &str| if own { format!("for (int64_t i = 0; i < x->len; i++) {s}") } else { String::new() };
            w!(self, "static void drop_{n}({n} *x) {{ {} free(x->data); }}", each(&format!("drop_{c}(&x->data[i]);")));
            w!(self, "static {n} copy_{n}(const {n} *x) {{ if (!x->len) return ({n}){{0}}; {n} r = {{nm_alloc(x->len, sizeof *r.data), x->len, x->len}}; {} return r; }}",
                if own { format!("for (int64_t i = 0; i < x->len; i++) r.data[i] = copy_{c}(&x->data[i]);") } else { "memcpy(r.data, x->data, x->len * sizeof *r.data);".into() });
            let eq = self.eq(e, "a->data[i]", "b->data[i]");
            w!(self, "static bool eq_{n}(const {n} *a, const {n} *b) {{ if (a->len != b->len) return false; for (int64_t i = 0; i < a->len; i++) if (!({eq})) return false; return true; }}");
            w!(self, "static void show_{n}(nm_str *b, const {n} *x) {{ NM_LIT(b, \"[\"); for (int64_t i = 0; i < x->len; i++) {{ if (i) NM_LIT(b, \", \"); show_{c}(b, &x->data[i]); }} NM_LIT(b, \"]\"); }}");
            w!(self, "static inline void push_{n}({n} *x, {c} v) {{ if (x->len == x->cap) x->data = nm_grow(x->data, &x->cap, x->len + 1, sizeof v); x->data[x->len++] = v; }}");
            w!(self, "static void insert_{n}({n} *x, int64_t i, {c} v, const char *at) {{ nm_index(i, x->len + 1, at); push_{n}(x, v); memmove(x->data + i + 1, x->data + i, (x->len - 1 - i) * sizeof v); x->data[i] = v; }}");
            w!(self, "static {c} remove_{n}({n} *x, int64_t i, const char *at) {{ {c} v = x->data[nm_index(i, x->len, at)]; x->len--; memmove(x->data + i, x->data + i + 1, (x->len - i) * sizeof v); return v; }}");
            w!(self, "static inline void swap_{n}({n} *x, int64_t i, int64_t j, const char *at) {{ {c} v = x->data[nm_index(i, x->len, at)]; x->data[i] = x->data[nm_index(j, x->len, at)]; x->data[j] = v; }}");
            w!(self, "static {n} gen_{n}(void) {{ {n} r = {{0}}; nm_depth++; while (r.len < 40 && nm_more()) push_{n}(&r, gen_{c}()); nm_depth--; return r; }}");
            return;
        }
        let fields = self.env.fields(t);
        let vars: Vec<(String, Vec<(String, Ty)>)> = match fields {
            Some(f) => vec![(String::new(), f.iter().map(|f| (format!("f_{}", f.0), f.1.clone())).collect())],
            None => self.env.variants(t).unwrap().into_iter().enumerate().map(|(i, (n, ts))| (n, ts.into_iter().enumerate().map(|(j, t)| (format!("u.v{i}.f{j}"), t)).collect())).collect(),
        };
        let is_enum = fields.is_none();
        let (mut drop, mut copy, mut eq, mut show, mut gen) = (String::new(), String::new(), String::new(), String::new(), String::new());
        for (i, (name, fs)) in vars.iter().enumerate() {
            let case = if is_enum { format!("case {i}: ") } else { String::new() };
            for s in [&mut drop, &mut copy, &mut eq, &mut show, &mut gen] {
                *s += &case;
            }
            let label = if is_enum { name.clone() } else { format!("{t} {{ ") };
            write!(show, "NM_LIT(b, {}); ", cstr(&label)).unwrap();
            if is_enum && !fs.is_empty() {
                show += "NM_LIT(b, \"(\"); ";
            }
            for (j, (f, ft)) in fs.iter().enumerate() {
                let c = self.ty(ft);
                if owned(ft) {
                    write!(drop, "drop_{c}(&x->{f}); ").unwrap();
                    write!(copy, "r.{f} = copy_{c}(&x->{f}); ").unwrap();
                }
                write!(eq, "if (!({})) return false; ", self.eq(ft, &format!("a->{f}"), &format!("b->{f}"))).unwrap();
                if j > 0 {
                    show += "NM_LIT(b, \", \"); ";
                }
                if !is_enum {
                    write!(show, "NM_LIT(b, {}); ", cstr(&format!("{}: ", &f[2..]))).unwrap();
                }
                write!(show, "show_{c}(b, &x->{f}); ").unwrap();
                write!(gen, "r.{f} = gen_{c}(); ").unwrap();
            }
            show += if !is_enum { "NM_LIT(b, \" }\"); " } else if fs.is_empty() { "" } else { "NM_LIT(b, \")\"); " };
            if is_enum {
                for s in [&mut drop, &mut copy, &mut eq, &mut show, &mut gen] {
                    *s += "break; ";
                }
            }
        }
        let sw = |on: &str, body: String| if is_enum { format!("switch ({on}) {{ {body}}}") } else { body };
        w!(self, "static void drop_{n}({n} *x) {{ {} }}", sw("x->tag", drop));
        w!(self, "static {n} copy_{n}(const {n} *x) {{ {n} r = *x; {} return r; }}", sw("x->tag", copy));
        w!(self, "static bool eq_{n}(const {n} *a, const {n} *b) {{ {} {} return true; }}", if is_enum { "if (a->tag != b->tag) return false;" } else { "" }, sw("a->tag", eq));
        w!(self, "static void show_{n}(nm_str *b, const {n} *x) {{ {} }}", sw("x->tag", show));
        let tag = if is_enum { format!("r.tag = nm_draw({});", vars.len()) } else { String::new() };
        w!(self, "static {n} gen_{n}(void) {{ {n} r = {{0}}; {tag} {} return r; }}", sw("r.tag", gen));
    }

    fn eq(&mut self, t: &Ty, a: &str, b: &str) -> String {
        if owned(t) {
            format!("eq_{}(&{a}, &{b})", self.ty(t))
        } else {
            format!("{a} == {b}")
        }
    }

    // ---- names and places in the source

    fn at(&self, s: Span) -> String {
        let src = &self.srcs[s.file];
        let (l, c) = src.line_col(s.lo);
        cstr(&format!("{}:{l}:{c}", src.name))
    }
    fn text(&self, s: Span) -> &'a str {
        &self.srcs[s.file].text[s.lo..s.hi]
    }
    /// Whether a check can be left out.
    fn proved(&self, id: Id, k: K) -> bool {
        !self.keep && self.proof.ok(id, k)
    }
    /// Position for a check; a failing check that was proved is our own bug.
    fn at_check(&self, s: Span, id: Id, k: K) -> String {
        let at = self.at(s);
        if self.keep && self.proof.ok(id, k) {
            return format!("\"PROVER BUG: \" {at}");
        }
        at
    }
    fn vname(&self, v: usize) -> String {
        format!("{}_{v}", self.info.vars[v].name)
    }
    /// A variable as a C lvalue.
    fn lv(&self, v: usize) -> String {
        if let Some(a) = self.alias.get(&v) {
            return a.clone();
        }
        match self.info.vars[v].kind {
            VK::Val => self.vname(v),
            _ => format!("(*{})", self.vname(v)),
        }
    }
    fn next(&mut self) -> usize {
        self.n += 1;
        self.n
    }

    fn params(&mut self, f: &Func, names: bool) -> String {
        let mut s = String::new();
        for p in &f.params {
            let c = self.ty(&p.ty);
            let star = match p.mode {
                Mode::Mut => "*",
                Mode::Read if owned(&p.ty) => "const *",
                _ => "",
            };
            let n = if names { self.vname(self.info.var[&p.id]) } else { String::new() };
            write!(s, ", {c} {star}{n}").unwrap();
        }
        for (n, _) in &f.needs {
            write!(s, ", const S_{n} *{}", if names { format!("s_{n}") } else { String::new() }).unwrap();
        }
        s
    }

    // ---- cleanup

    fn sweep(&mut self, from: usize) {
        for i in (from..self.clean.len()).rev() {
            let line = match &self.clean[i] {
                Clean::Drop(t, v) => {
                    let (t, v) = (t.clone(), v.clone());
                    format!("drop_{}(&{v});", self.ty(&t))
                }
                Clean::Join(s, at) => format!("nm_join(&{s}, {at});"),
            };
            w!(self, "{line}");
        }
    }
    fn scoped<X>(&mut self, f: impl FnOnce(&mut Self) -> X) -> X {
        let n = self.clean.len();
        w!(self, "{{");
        let x = f(self);
        self.sweep(n);
        self.clean.truncate(n);
        w!(self, "}}");
        x
    }
    /// Name a value; an owned one is dropped at the end of the statement unless moved.
    fn tmp(&mut self, t: &Ty, init: &str) -> String {
        let c = self.ty(t);
        let n = format!("x{}", self.next());
        w!(self, "{c} {n} = {init};");
        if owned(t) {
            self.clean.push(Clean::Drop(t.clone(), n.clone()));
        }
        n
    }
    fn mv(&mut self, t: &Ty, lv: &str) -> String {
        if owned(t) {
            format!("mv_{}(&{lv})", self.ty(t))
        } else {
            lv.into()
        }
    }

    // ---- functions

    fn function(&mut self, f: &'a Func, this: Option<(&str, usize)>) {
        self.f = Some(f);
        self.clean.clear();
        if let Some((t, v)) = this {
            let n = self.vname(v);
            w!(self, "T_{t} *{n} = self_;");
        }
        for p in f.params.iter().filter(|p| p.mode == Mode::Move && owned(&p.ty)) {
            let v = self.vname(self.info.var[&p.id]);
            self.clean.push(Clean::Drop(p.ty.clone(), v));
        }
        let r = self.info.result[&f.id];
        let (c, r) = (self.ty(&f.ret), self.vname(r));
        w!(self, "{c} {r};");
        let mut olds = vec![];
        for e in &f.ensures {
            if !self.proved(e.id, K::Hold) {
                find_olds(e, &mut olds);
            }
        }
        for (id, e) in olds {
            let v = self.scoped_value(e, id);
            w!(self, "{v}");
        }
        self.block(&f.body);
        if f.ret == Ty::Unit {
            self.leave("0");
        } else {
            let at = self.at(f.name_span);
            w!(self, "nm_trap({at}, \"end of function reached\");");
        }
    }

    fn scoped_value(&mut self, e: &'a Expr, id: Id) -> String {
        let t = self.info.ty[e.id].clone();
        let c = self.ty(&t);
        w!(self, "{c} old_{id};");
        self.scoped(|g| {
            let v = g.rval(e);
            w!(g, "old_{id} = {v};");
        });
        String::new()
    }

    /// Set the result, check `ensures`, clean everything up and return.
    fn leave(&mut self, value: &str) {
        let f = self.f.unwrap();
        let r = self.vname(self.info.result[&f.id]);
        w!(self, "{r} = {value};");
        for e in &f.ensures {
            if !self.proved(e.id, K::Hold) {
                self.scoped(|g| g.must(e, e.span, e.id, K::Hold, "ensures"));
            }
        }
        self.sweep(0);
        w!(self, "return {r};");
    }

    /// Stop the program unless `e` holds.
    fn must(&mut self, e: &'a Expr, at: Span, id: Id, k: K, what: &str) {
        let v = self.rval(e);
        let (at, t) = (self.at_check(at, id, k), cstr(&format!("{what} `{}` does not hold", self.text(e.span))));
        w!(self, "if (unlikely(!{v})) nm_trap({at}, \"%s\", {t});");
    }

    fn block(&mut self, b: &'a Block) {
        self.scoped(|g| b.stmts.iter().for_each(|s| g.stmt(s)));
    }

    fn invariants(&mut self, invs: &'a [Expr]) {
        for i in invs {
            // One check serves the first round and all later ones.
            let k = if self.proof.ok(i.id, K::Entry) { K::Keep } else { K::Entry };
            if !self.proved(i.id, k) {
                self.scoped(|g| g.must(i, i.span, i.id, k, "invariant"));
            }
        }
    }

    fn jump(&mut self, to: &str) {
        let (n, l) = *self.loops.last().unwrap();
        self.sweep(n);
        w!(self, "goto {to}_{l};");
    }

    /// The loop's body with its `continue` label.
    fn body(&mut self, b: &'a Block) -> usize {
        let l = self.next();
        self.loops.push((self.clean.len(), l));
        self.block(b);
        self.loops.pop();
        w!(self, "cont_{l}:;");
        l
    }

    fn stmt(&mut self, s: &'a Stmt) {
        match &s.k {
            SK::Let { init, .. } => {
                let t = match self.info.var.get(&s.id) {
                    Some(v) => self.info.vars[*v].ty.clone(),
                    None => self.info.ty[init.id].clone(),
                };
                let n = match self.info.var.get(&s.id) {
                    Some(v) => self.vname(*v),
                    None => format!("x{}", self.next()),
                };
                let c = self.ty(&t);
                w!(self, "{c} {n};");
                self.scoped(|g| {
                    let v = g.value(init);
                    w!(g, "{n} = {v};");
                });
                if owned(&t) {
                    self.clean.push(Clean::Drop(t, n));
                }
            }
            SK::Assign { place, op, rhs } => self.scoped(|g| {
                let t = g.info.ty[place.id].clone();
                match op {
                    Some(op) => {
                        let r = g.rval(rhs);
                        let p = g.place(place);
                        let v = g.arith(*op, &p, &r, s.id, s.span);
                        w!(g, "{p} = {v};");
                    }
                    None => {
                        let v = g.value(rhs);
                        let v = g.tmp(&t, &v);
                        let p = g.place(place);
                        if owned(&t) {
                            let c = g.ty(&t);
                            w!(g, "drop_{c}(&{p});");
                        }
                        let v = g.mv(&t, &v);
                        w!(g, "{p} = {v};");
                    }
                }
            }),
            SK::Expr(e) => self.scoped(|g| {
                g.rval(e);
            }),
            SK::If { cond, then, els } => {
                let c = format!("c{}", self.next());
                w!(self, "bool {c};");
                self.scoped(|g| {
                    let v = g.rval(cond);
                    w!(g, "{c} = {v};");
                });
                w!(self, "if ({c})");
                self.block(then);
                if let Some(b) = els {
                    w!(self, "else");
                    self.block(b);
                }
            }
            SK::While { cond, invs, body } => {
                w!(self, "for (;;) {{");
                self.invariants(invs);
                let c = format!("c{}", self.next());
                w!(self, "bool {c};");
                self.scoped(|g| {
                    let v = g.rval(cond);
                    w!(g, "{c} = {v};");
                });
                w!(self, "if (!{c}) break;");
                let l = self.body(body);
                w!(self, "}}\nbrk_{l}:;");
            }
            SK::Range { lo, hi, invs, body, .. } => {
                let n = self.vname(self.info.var[&s.id]);
                self.scoped(|g| {
                    let lo = g.rval(lo);
                    let hi = g.rval(hi);
                    w!(g, "for (int64_t {n} = {lo};; {n}++) {{");
                    g.invariants(invs);
                    w!(g, "if ({n} >= {hi}) break;");
                    let l = g.body(body);
                    w!(g, "}}\nbrk_{l}:;");
                });
            }
            SK::Each { list, body, .. } => {
                let v = self.info.var[&s.id];
                let (n, var) = (self.vname(v), self.info.vars[v].clone());
                self.scoped(|g| {
                    let l = g.refer(list);
                    let (c, i) = (g.ty(&var.ty), g.next());
                    let lt = g.ty(&g.info.ty[list.id].clone());
                    w!(g, "const {lt} *l{i} = &{l};\nfor (int64_t i{i} = 0; i{i} < l{i}->len; i{i}++) {{");
                    if var.kind == VK::Ref {
                        w!(g, "const {c} *{n} = &l{i}->data[i{i}];");
                    } else {
                        w!(g, "{c} {n} = l{i}->data[i{i}];");
                    }
                    let l = g.body(body);
                    w!(g, "}}\nbrk_{l}:;");
                });
            }
            SK::Match { on, arms } => self.scoped(|g| {
                let t = g.info.ty[on.id].clone();
                let m = g.refer(on);
                let c = g.ty(&t);
                let i = g.next();
                w!(g, "{c} *m{i} = ({c} *)&{m};");
                let vars = g.env.variants(&t).unwrap();
                for a in arms {
                    let Some(n) = a.variant.as_ref().map(|v| vars.iter().position(|x| x.0 == *v).unwrap()) else {
                        g.block(&a.body);
                        continue;
                    };
                    w!(g, "if (m{i}->tag == {n})");
                    g.scoped(|g| {
                        for (j, b) in a.binds.iter().enumerate() {
                            let Some(v) = g.info.var.get(&b.id) else { continue };
                            let (n2, var) = (g.vname(*v), g.info.vars[*v].clone());
                            let (c, f) = (g.ty(&var.ty), format!("m{i}->u.v{n}.f{j}"));
                            if var.kind == VK::Ref {
                                w!(g, "const {c} *{n2} = &{f};");
                            } else {
                                let x = g.mv(&var.ty, &f);
                                w!(g, "{c} {n2} = {x};");
                                if owned(&var.ty) {
                                    g.clean.push(Clean::Drop(var.ty, n2));
                                }
                            }
                        }
                        g.block(&a.body);
                    });
                    w!(g, "else");
                }
                w!(g, "{{}}");
            }),
            SK::Return(e) => {
                let v = match e {
                    None => "0".into(),
                    Some(e) if returned_local(e, self.info) => {
                        let t = self.info.ty[e.id].clone();
                        let lv = self.place(e);
                        self.mv(&t, &lv)
                    }
                    // Its leftovers are cleaned up by `leave` itself.
                    Some(e) => self.value(e),
                };
                self.leave(&v);
            }
            SK::Break => self.jump("brk"),
            SK::Continue => self.jump("cont"),
            SK::Assert(e) => {
                if !self.proved(s.id, K::Hold) || matters(e, self.proof) {
                    self.scoped(|g| g.must(e, s.span, s.id, K::Hold, "assert"));
                }
            }
            SK::Prove(e) => {
                if self.keep {
                    self.scoped(|g| g.must(e, s.span, s.id, K::Hold, "prove"));
                }
            }
            SK::Scope(b) => {
                let n = format!("scope{}", self.next());
                let end = Span { lo: b.span.hi.saturating_sub(1), ..b.span };
                self.scoped(|g| {
                    w!(g, "nm_scope {n} = {{0}};");
                    let at = g.at(end);
                    g.clean.push(Clean::Join(n, at));
                    g.block(b);
                });
            }
            SK::Spawn(e) => self.scoped(|g| g.spawn(e)),
            SK::Provide { svc, val, body } => self.scoped(|g| {
                let t = g.info.ty[val.id].clone();
                let p = match &val.k {
                    EK::Mut(x) => g.place(x),
                    _ => {
                        let v = g.value(val);
                        g.tmp(&t, &v)
                    }
                };
                let i = g.next();
                let ms: String = g.env.svcs[svc.as_str()].methods.iter().map(|m| format!(", m_{svc}_{t}_{}", m.name)).collect();
                w!(g, "pthread_mutex_t mu{i} = PTHREAD_MUTEX_INITIALIZER;");
                w!(g, "const S_{svc} v{i} = {{&{p}, &mu{i}{ms}}};");
                w!(g, "{{ const S_{svc} *s_{svc} = &v{i};");
                g.block(body);
                w!(g, "}}");
            }),
        }
    }

    fn spawn(&mut self, e: &'a Expr) {
        let (EK::Call(_, args), Some(Callee::Fn(f))) = (&e.k, self.info.call.get(&e.id)) else { unreachable!() };
        let f = &self.env.prog.fns[*f];
        let vals = self.args(&f.params.iter().map(|p| (p.mode, p.ty.clone())).collect::<Vec<_>>(), args);
        self.requires(f, &vals, e);
        let n = self.next();
        let (mut fields, mut init, mut call, mut drops) = (String::new(), vec![], vec![], String::new());
        for (i, ((p, a), v)) in f.params.iter().zip(args).zip(&vals).enumerate() {
            let c = self.ty(&p.ty);
            let by_ref = p.mode == Mode::Mut || (p.mode == Mode::Read && owned(&p.ty) && is_place(a, self.info));
            if by_ref {
                write!(fields, "{c} *a{i}; ").unwrap();
                init.push(format!("({c} *)({})", v.pass));
                call.push(format!("e->a{i}"));
            } else {
                write!(fields, "{c} a{i}; ").unwrap();
                if p.mode == Mode::Read && owned(&p.ty) {
                    init.push(self.mv(&p.ty, &v.seen));
                    call.push(format!("&e->a{i}"));
                    write!(drops, "drop_{c}(&e->a{i}); ").unwrap();
                } else {
                    init.push(v.pass.clone());
                    call.push(format!("e->a{i}"));
                }
            }
        }
        for (s, _) in &f.needs {
            write!(fields, "const S_{s} *s_{s}; ").unwrap();
            init.push(format!("s_{s}"));
            call.push(format!("e->s_{s}"));
        }
        if fields.is_empty() {
            fields += "char none; ";
        }
        let scope = self
            .clean
            .iter()
            .rev()
            .find_map(|c| match c {
                Clean::Join(s, _) => Some(s.clone()),
                _ => None,
            })
            .unwrap();
        let name = &f.name;
        writeln!(self.tasks, "typedef struct {{ {fields}}} env{n};\nstatic void task{n}(void *p) {{ env{n} *e = p; f_{name}({}); {drops}free(e); }}", call.join(", ")).unwrap();
        let at = self.at(e.span);
        w!(self, "env{n} *e{n} = nm_alloc(1, sizeof *e{n});\n*e{n} = (env{n}){{{}}};\nnm_spawn(&{scope}, task{n}, e{n}, {at});", init.join(", "));
    }

    // ---- expressions

    /// A place as a C lvalue, with its index checks emitted.
    fn place(&mut self, e: &'a Expr) -> String {
        match &e.k {
            EK::Name(_) => self.lv(self.info.var[&e.id]),
            EK::Field(b, f) => format!("{}.f_{f}", self.refer(b)),
            EK::Index(b, i) => {
                let b = self.refer(b);
                let i = self.rval(i);
                if !self.proved(e.id, K::Index) {
                    let at = self.at_check(e.span, e.id, K::Index);
                    w!(self, "nm_index({i}, {b}.len, {at});");
                }
                format!("{b}.data[{i}]")
            }
            _ => unreachable!(),
        }
    }

    /// Something to read from: the place itself, or a named temporary.
    fn refer(&mut self, e: &'a Expr) -> String {
        if is_place(e, self.info) {
            return self.place(e);
        }
        self.rval(e)
    }

    /// A value its place can keep.
    fn value(&mut self, e: &'a Expr) -> String {
        let t = self.info.ty[e.id].clone();
        if let EK::Move(x) = &e.k {
            let lv = self.place(x);
            return self.mv(&t, &lv);
        }
        let v = self.rval(e);
        self.mv(&t, &v)
    }

    fn arith(&mut self, op: Op, a: &str, b: &str, id: Id, span: Span) -> String {
        // One runtime function makes both checks of a division.
        let zero = matches!(op, Op::Div | Op::Rem) && !self.proof.ok(id, K::DivZero);
        let at = self.at_check(span, id, if zero { K::DivZero } else { K::Overflow });
        let (f, sign) = match op {
            Op::Add => ("add", "+"),
            Op::Sub => ("sub", "-"),
            Op::Mul => ("mul", "*"),
            Op::Div => return format!("nm_div({a}, {b}, {at})"),
            _ => return format!("nm_rem({a}, {b}, {at})"),
        };
        if self.proved(id, K::Overflow) {
            // Unsigned, so even a wrong proof would not be undefined behavior here.
            format!("(int64_t)((uint64_t){a} {sign} (uint64_t){b})")
        } else {
            format!("nm_{f}({a}, {b}, {at})")
        }
    }

    /// Evaluate to a literal or a name. An owned name is dropped with the statement.
    fn rval(&mut self, e: &'a Expr) -> String {
        let t = self.info.ty[e.id].clone();
        match &e.k {
            EK::Int(n) => format!("INT64_C({n})"),
            EK::Bool(b) => b.to_string(),
            EK::Str(ps) => match &ps[..] {
                [StrPart::Lit(s)] => {
                    let n = self.tmp(&t, &format!("{{(char *){}, {}, 0}}", cstr(s), s.len()));
                    self.clean.pop();
                    n
                }
                ps => {
                    let b = self.tmp(&t, "{0}");
                    for p in ps {
                        match p {
                            StrPart::Lit(s) => w!(self, "nm_puts(&{b}, {}, {});", cstr(s), s.len()),
                            StrPart::Expr(x) => {
                                let xt = self.info.ty[x.id].clone();
                                let mut v = self.refer(x);
                                if xt == Ty::Str {
                                    w!(self, "nm_puts(&{b}, {v}.data, {v}.len);");
                                } else {
                                    if !owned(&xt) {
                                        v = self.tmp(&xt, &v);
                                    }
                                    let c = self.ty(&xt);
                                    w!(self, "show_{c}(&{b}, &{v});");
                                }
                            }
                        }
                    }
                    b
                }
            },
            EK::Name(_) | EK::Field(..) if self.info.unit_variant.contains_key(&e.id) => {
                let i = self.info.unit_variant[&e.id];
                self.tmp(&t, &format!("{{{i}}}"))
            }
            EK::Name(_) | EK::Field(..) | EK::Index(..) => {
                let p = match &e.k {
                    EK::Index(b, _) if self.info.ty[b.id] == Ty::Str => format!("(uint8_t){}", self.place(e)),
                    _ => self.place(e),
                };
                if owned(&t) && !is_place(e, self.info) {
                    // A part of a temporary: take it, the rest is dropped.
                    let v = self.mv(&t, &p);
                    return self.tmp(&t, &v);
                }
                if owned(&t) {
                    return p;
                }
                self.tmp(&t, &p)
            }
            EK::Call(_, args) => self.call(e, args, &t),
            EK::Neg(x) => {
                if let EK::Int(n) = x.k {
                    return if n > i64::MAX as i128 { "INT64_MIN".into() } else { format!("INT64_C(-{n})") };
                }
                let v = self.rval(x);
                let v = self.arith(Op::Sub, "INT64_C(0)", &v, e.id, e.span);
                self.tmp(&t, &v)
            }
            EK::Not(x) => {
                let v = self.rval(x);
                self.tmp(&t, &format!("!{v}"))
            }
            EK::Bin(op @ (Op::And | Op::Or | Op::Implies), a, b) => {
                let a = self.rval(a);
                let (go, init) = match op {
                    Op::And => (a.clone(), "false"),
                    Op::Or => (format!("!{a}"), "true"),
                    _ => (a.clone(), "true"),
                };
                let r = self.tmp(&t, init);
                w!(self, "if ({go})");
                self.scoped(|g| {
                    let b = g.rval(b);
                    w!(g, "{r} = {b};");
                });
                r
            }
            EK::Bin(op, a, b) => {
                let at = self.info.ty[a.id].clone();
                let (x, y) = (self.refer(a), self.refer(b));
                // An integer place is read now, before anything else can change it.
                let v = match op {
                    Op::Eq | Op::Ne => {
                        let q = self.eq(&at, &x, &y);
                        if *op == Op::Eq { q } else { format!("!({q})") }
                    }
                    Op::Lt | Op::Le | Op::Gt | Op::Ge if at == Ty::Str => format!("nm_cmp(&{x}, &{y}) {} 0", op.text()),
                    Op::Lt | Op::Le | Op::Gt | Op::Ge => format!("{x} {} {y}", op.text()),
                    _ => self.arith(*op, &x, &y, e.id, e.span),
                };
                self.tmp(&t, &v)
            }
            EK::Struct(_, fs) => {
                let vs: Vec<_> = fs.iter().map(|(n, x)| format!(".f_{n} = {}", self.held(x))).collect();
                self.tmp(&t, &format!("{{{}}}", if vs.is_empty() { "0".into() } else { vs.join(", ") }))
            }
            EK::List(xs) => {
                if xs.is_empty() {
                    return self.tmp(&t, "{0}");
                }
                let n = xs.len();
                let l = self.tmp(&t, "{0}");
                w!(self, "{l}.data = nm_alloc({n}, sizeof *{l}.data); {l}.cap = {n};");
                for (i, x) in xs.iter().enumerate() {
                    let v = self.value(x);
                    w!(self, "{l}.data[{i}] = {v}; {l}.len = {};", i + 1);
                }
                l
            }
            EK::Chan(el, cap) => {
                let cap = self.rval(cap);
                let (c, at) = (self.ty(el), self.at(e.span));
                let d = if owned(el) { format!("(void (*)(void *))drop_{c}") } else { "0".into() };
                self.tmp(&t, &format!("nm_chan_new(sizeof({c}), {cap}, {d}, {at})"))
            }
            EK::Move(_) => {
                let v = self.value(e);
                self.tmp(&t, &v)
            }
            EK::Copy(x) => {
                let p = self.refer(x);
                if !owned(&t) {
                    return self.tmp(&t, &p);
                }
                let c = self.ty(&t);
                self.tmp(&t, &format!("copy_{c}(&{p})"))
            }
            EK::Mut(x) => self.place(x),
            EK::Old(_) => format!("old_{}", e.id),
            EK::Try(x) => {
                let xt = self.info.ty[x.id].clone();
                let v = self.value(x);
                let r = self.tmp(&xt, &v);
                let (good, bad) = if matches!(xt, Ty::Option(_)) { (1, 0) } else { (0, 1) };
                let ret = self.ty(&self.f.unwrap().ret.clone());
                w!(self, "if ({r}.tag == {bad}) {{");
                let out = match &xt {
                    Ty::Result(_, err) => {
                        let v = self.mv(err, &format!("{r}.u.v1.f0"));
                        format!("({ret}){{1, .u.v1.f0 = {v}}}")
                    }
                    _ => format!("({ret}){{0}}"),
                };
                self.leave(&out);
                w!(self, "}}");
                if t == Ty::Unit {
                    return "0".into();
                }
                let v = self.mv(&t, &format!("{r}.u.v{good}.f0"));
                self.tmp(&t, &v)
            }
        }
    }

    /// A value that waits for its siblings: name it, so an early return still drops it.
    fn held(&mut self, e: &'a Expr) -> String {
        let t = self.info.ty[e.id].clone();
        let v = self.rval(e);
        self.mv(&t, &v)
    }

    fn args(&mut self, params: &[(Mode, Ty)], args: &'a [Expr]) -> Vec<Arg> {
        params
            .iter()
            .zip(args)
            .map(|((mode, t), a)| match mode {
                Mode::Mut => {
                    let EK::Mut(x) = &a.k else { unreachable!() };
                    let p = self.place(x);
                    Arg { pass: format!("&{p}"), seen: p }
                }
                Mode::Read if owned(t) => {
                    let p = self.refer(a);
                    Arg { pass: format!("&{p}"), seen: p }
                }
                _ => {
                    let v = self.rval(a);
                    Arg { pass: self.mv(t, &v), seen: v }
                }
            })
            .collect()
    }

    fn requires(&mut self, f: &'a Func, vals: &[Arg], e: &Expr) {
        for (j, r) in f.requires.iter().enumerate() {
            if self.proved(e.id, K::Req(j)) {
                continue;
            }
            let new = f.params.iter().zip(vals).map(|(p, v)| (self.info.var[&p.id], v.seen.clone())).collect();
            let old = std::mem::replace(&mut self.alias, new);
            self.scoped(|g| g.must(r, e.span, e.id, K::Req(j), &format!("`{}` requires", f.name)));
            self.alias = old;
        }
    }

    fn call(&mut self, e: &'a Expr, args: &'a [Expr], t: &Ty) -> String {
        let info = self.info;
        match &info.call[&e.id] {
            Callee::Variant(i) => {
                let vs: Vec<_> = args.iter().map(|a| self.held(a)).collect();
                let u = if vs.is_empty() { String::new() } else { format!(", .u.v{i} = {{{}}}", vs.join(", ")) };
                self.tmp(t, &format!("{{{i}{u}}}"))
            }
            Callee::Fn(i) => {
                let f = &self.env.prog.fns[*i];
                let vals = self.args(&f.params.iter().map(|p| (p.mode, p.ty.clone())).collect::<Vec<_>>(), args);
                self.requires(f, &vals, e);
                let pass: Vec<_> = vals.into_iter().map(|v| v.pass).chain(f.needs.iter().map(|n| format!("s_{}", n.0))).collect();
                self.tmp(t, &format!("f_{}({})", f.name, pass.join(", ")))
            }
            Callee::Svc(s, i) => {
                let m = &self.env.svcs[s.as_str()].methods[*i];
                let vals = self.args(&m.params.iter().map(|p| (p.mode, p.ty.clone())).collect::<Vec<_>>(), args);
                let pass: String = vals.into_iter().map(|v| format!(", {}", v.pass)).collect();
                // Tasks may share a service, so its functions run one at a time.
                w!(self, "if (s_{s}->mu) pthread_mutex_lock(s_{s}->mu);");
                let r = self.tmp(t, &format!("s_{s}->m{i}(s_{s}->self{pass})"));
                w!(self, "if (s_{s}->mu) pthread_mutex_unlock(s_{s}->mu);");
                r
            }
            Callee::Builtin(b) => self.builtin(e, b, args, t),
        }
    }

    fn builtin(&mut self, e: &'a Expr, name: &str, args: &'a [Expr], t: &Ty) -> String {
        let at = self.at_check(e.span, e.id, K::Index);
        let a = match &args[0].k {
            EK::Mut(x) => self.place(x),
            _ => self.refer(&args[0]),
        };
        let at_ = &args[0];
        let c = self.ty(&self.info.ty[at_.id].clone());
        match name {
            "len" => self.tmp(t, &format!("{a}.len")),
            "is_some" | "is_err" => self.tmp(t, &format!("{a}.tag == 1")),
            "is_none" | "is_ok" => self.tmp(t, &format!("{a}.tag == 0")),
            "take" => {
                let v = self.mv(t, &a);
                self.tmp(t, &v)
            }
            "push" => {
                let v = self.value(&args[1]);
                w!(self, "push_{c}(&{a}, {v});");
                "0".into()
            }
            "pop" => {
                let r = self.tmp(t, "{0}");
                w!(self, "if ({a}.len) {{ {r}.tag = 1; {r}.u.v1.f0 = {a}.data[--{a}.len]; }}");
                r
            }
            "insert" => {
                let i = self.rval(&args[1]);
                let v = self.value(&args[2]);
                w!(self, "insert_{c}(&{a}, {i}, {v}, {at});");
                "0".into()
            }
            "remove" => {
                let i = self.rval(&args[1]);
                self.tmp(t, &format!("remove_{c}(&{a}, {i}, {at})"))
            }
            "swap" => {
                let (i, j) = (self.rval(&args[1]), self.rval(&args[2]));
                w!(self, "swap_{c}(&{a}, {i}, {j}, {at});");
                "0".into()
            }
            "send" => {
                let el = self.info.ty[args[1].id].clone();
                let v = self.value(&args[1]);
                let v = self.tmp(&el, &v);
                w!(self, "nm_send({a}, &{v}, {at});");
                if owned(&el) {
                    // The channel owns it now.
                    let c = self.ty(&el);
                    w!(self, "{v} = ({c}){{0}};");
                }
                "0".into()
            }
            "recv" => {
                let r = self.tmp(t, "{0}");
                w!(self, "{r}.tag = nm_recv({a}, &{r}.u.v1.f0, {at});");
                r
            }
            "close" => {
                w!(self, "nm_close({a});");
                "0".into()
            }
            "split" => {
                let s = self.refer(&args[1]);
                self.tmp(t, &format!("nm_split(&{a}, &{s}, {at})"))
            }
            "slice" => {
                let (i, j) = (self.rval(&args[1]), self.rval(&args[2]));
                self.tmp(t, &format!("nm_slice(&{a}, {i}, {j}, {at})"))
            }
            "trim" => self.tmp(t, &format!("nm_trim(&{a})")),
            "parse_int" => {
                let r = self.tmp(t, "{0}");
                w!(self, "{r}.tag = nm_parse(&{a}, &{r}.u.v1.f0);");
                r
            }
            _ => unreachable!(),
        }
    }

    // ---- tests

    fn test_main(&mut self) {
        let prog = self.env.prog;
        let mut table = String::new();
        for (i, f) in prog.tests.iter().enumerate() {
            self.clean.clear();
            w!(self, "static void run_{i}(bool show) {{");
            let mut pass = vec![];
            for p in &f.params {
                let v = self.vname(self.info.var[&p.id]);
                let c = self.ty(&p.ty);
                w!(self, "{c} {v} = gen_{c}();");
                self.alias.insert(self.info.var[&p.id], v.clone());
                pass.push(if owned(&p.ty) { format!("&{v}") } else { v });
            }
            for r in &f.requires {
                w!(self, "{{");
                let v = self.rval(r);
                w!(self, "if (!{v}) _exit(77);\n}}");
            }
            if !f.params.is_empty() {
                w!(self, "if (show) {{ nm_str b = {{0}};");
                for (j, p) in f.params.iter().enumerate() {
                    let (v, c) = (self.vname(self.info.var[&p.id]), self.ty(&p.ty));
                    w!(self, "NM_LIT(&b, {}); show_{c}(&b, &{v});", cstr(&format!("{}{} = ", if j == 0 { "with " } else { ", " }, p.name)));
                }
                w!(self, "NM_LIT(&b, \"\\n\"); fwrite(b.data, 1, b.len, stderr); }}");
            }
            self.alias.clear();
            w!(self, "t_{i}({});\n}}", pass.join(", "));
            write!(table, "{{{}, {}, {}, run_{i}}}, ", cstr(&f.name), self.at(f.name_span), !f.params.is_empty()).unwrap();
        }
        w!(self, "int main(int argc, char **argv) {{\nstatic const nm_test tests[] = {{{table}{{0}}}};\nnm_guard_stack();\nreturn nm_run_tests(tests, {}, argc, argv);\n}}", prog.tests.len());
    }
}

/// Whether `e` names something that exists already.
pub fn is_place(e: &Expr, info: &Info) -> bool {
    root_var(e, info).is_some()
}

fn find_olds<'a>(e: &'a Expr, out: &mut Vec<(Id, &'a Expr)>) {
    match &e.k {
        EK::Old(x) => out.push((e.id, x)),
        EK::Field(x, _) | EK::Neg(x) | EK::Not(x) => find_olds(x, out),
        EK::Index(a, b) | EK::Bin(_, a, b) => {
            find_olds(a, out);
            find_olds(b, out);
        }
        EK::Call(_, xs) => xs.iter().for_each(|x| find_olds(x, out)),
        _ => {}
    }
}

/// Whether a proved `assert` must still be evaluated: it calls something, or a
/// check inside it can stop the program.
fn matters(e: &Expr, proof: &Proof) -> bool {
    let stops = [K::Overflow, K::DivZero, K::Index].iter().any(|k| proof.checks.get(&(e.id, *k)).is_some_and(|c| !c.ok));
    let m = |x: &Expr| matters(x, proof);
    stops
        || match &e.k {
            EK::Call(..) | EK::Try(_) | EK::Move(_) => true,
            EK::Field(x, _) | EK::Neg(x) | EK::Not(x) | EK::Copy(x) => m(x),
            EK::Index(a, b) | EK::Bin(_, a, b) => m(a) || m(b),
            EK::Struct(_, fs) => fs.iter().any(|f| m(&f.1)),
            EK::List(xs) => xs.iter().any(m),
            EK::Str(ps) => ps.iter().any(|p| matches!(p, StrPart::Expr(x) if m(x))),
            _ => false,
        }
}
