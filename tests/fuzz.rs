//! Random programs against the compiler's two big promises: a check it calls
//! proved never fails, and a program it accepts never misuses memory.
//!
//! `NEMO_FUZZ=200 cargo test --release --test fuzz` runs more rounds.

use std::fmt::Write;
use std::process::Command;

struct R(u64);
impl R {
    fn n(&mut self, below: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % below
    }
    fn of<T: Clone>(&mut self, xs: &[T]) -> T {
        xs[self.n(xs.len())].clone()
    }
}

const TYPES: &[&str] = &["int", "int", "int", "bool", "str", "[int]", "[int]", "[str]", "Pair", "Bag", "Kind", "Option[int]", "[Bag]"];
const SHARED: &str = "struct Pair { a: int, b: int }
struct Bag { name: str, items: [int], kind: Kind, pair: Pair }
enum Kind { Zero, One(int), Two(str, [int]) }
";

#[derive(Clone)]
struct V {
    name: String,
    ty: &'static str,
    can_change: bool,
    /// A whole local, so it can be moved.
    local: bool,
}
#[derive(Clone)]
struct F {
    name: String,
    params: Vec<(&'static str, &'static str)>,
    ret: &'static str,
}

struct Gen {
    r: R,
    vars: Vec<V>,
    fns: Vec<F>,
    n: usize,
    ret: Option<&'static str>,
    loops: usize,
}

impl Gen {
    /// A readable place of this type, possibly inside another value.
    fn place(&mut self, ty: &str, change: bool) -> Option<String> {
        let mut found = vec![];
        for v in self.vars.iter().filter(|v| v.can_change || !change) {
            let n = &v.name;
            let mut add = |p: String, t: &str| {
                if t == ty {
                    found.push(p)
                }
            };
            add(n.clone(), v.ty);
            match v.ty {
                "Pair" => {
                    add(format!("{n}.a"), "int");
                    add(format!("{n}.b"), "int");
                }
                "Bag" => {
                    add(format!("{n}.name"), "str");
                    add(format!("{n}.items"), "[int]");
                    add(format!("{n}.kind"), "Kind");
                    add(format!("{n}.pair"), "Pair");
                    add(format!("{n}.pair.b"), "int");
                }
                "[int]" => add(format!("{n}[@]"), "int"),
                "[str]" => add(format!("{n}[@]"), "str"),
                "[Bag]" => {
                    add(format!("{n}[@]"), "Bag");
                    add(format!("{n}[@].items"), "[int]");
                }
                _ => {}
            }
        }
        if found.is_empty() {
            return None;
        }
        let p = self.r.of(&found);
        Some(if p.contains('@') { p.replace('@', &self.index()) } else { p })
    }

    fn index(&mut self) -> String {
        let ints: Vec<_> = self.vars.iter().filter(|v| v.ty == "int").map(|v| v.name.clone()).collect();
        match self.r.n(4) {
            0 if !ints.is_empty() => format!("{} - 1", self.r.of(&ints)),
            1 | 2 if !ints.is_empty() => self.r.of(&ints),
            _ => self.r.of(&["0", "0", "1", "2"]).into(),
        }
    }

    fn call(&mut self, f: &F, d: usize) -> String {
        let args: Vec<_> = f
            .params
            .iter()
            .map(|(mode, t)| match *mode {
                "mut " => match self.place(t, true) {
                    Some(p) => format!("mut {p}"),
                    None => "mut missing".into(),
                },
                "move " => self.owned(t, d),
                _ => self.e(t, d),
            })
            .collect();
        format!("{}({})", f.name, args.join(", "))
    }

    /// A value its new place can keep.
    fn owned(&mut self, ty: &'static str, d: usize) -> String {
        if ty == "int" || ty == "bool" {
            return self.e(ty, d);
        }
        if self.r.n(3) == 0 {
            let l: Vec<_> = self.vars.iter().filter(|v| v.local && v.ty == ty).map(|v| v.name.clone()).collect();
            if !l.is_empty() {
                return format!("move {}", self.r.of(&l));
            }
        }
        if self.r.n(3) == 0 {
            if let Some(p) = self.place(ty, false) {
                return format!("copy {p}");
            }
        }
        self.fresh(ty, d)
    }

    fn fresh(&mut self, ty: &'static str, d: usize) -> String {
        let fs: Vec<_> = self.fns.iter().filter(|f| f.ret == ty).cloned().collect();
        if d > 0 && !fs.is_empty() && self.r.n(4) == 0 {
            let f = self.r.of(&fs);
            return self.call(&f, d - 1);
        }
        let d1 = d.saturating_sub(1);
        match ty {
            "str" => match self.r.n(4) {
                0 if d > 0 => format!("\"<{{{}}}>\"", self.e("int", 0)),
                1 if d > 0 => format!("trim({})", self.e("str", d1)),
                _ => self.r.of(&["\"\"", "\"a\"", "\"b c \"", "\"-7\""]).into(),
            },
            "[int]" | "[str]" | "[Bag]" => {
                if ty == "[str]" && d > 0 && self.r.n(3) == 0 {
                    return format!("split({}, \" \")", self.e("str", d1));
                }
                let t = match ty {
                    "[int]" => "int",
                    "[str]" => "str",
                    _ => "Bag",
                };
                let n = self.r.n(4);
                let xs: Vec<_> = (0..n.max((ty != "[int]") as usize)).map(|_| self.owned(t, d1)).collect();
                if xs.is_empty() { "[0]".into() } else { format!("[{}]", xs.join(", ")) }
            }
            "Pair" => format!("Pair {{ a: {}, b: {} }}", self.e("int", d1), self.e("int", d1)),
            "Bag" => format!("Bag {{ name: {}, items: {}, kind: {}, pair: {} }}", self.owned("str", d1), self.owned("[int]", d1), self.owned("Kind", d1), self.owned("Pair", 0)),
            "Kind" => match self.r.n(3) {
                0 => "Kind.Zero".into(),
                1 => format!("Kind.One({})", self.e("int", d1)),
                _ => format!("Kind.Two({}, {})", self.owned("str", d1), self.owned("[int]", d1)),
            },
            "Option[int]" => match self.r.n(3) {
                0 => format!("parse_int({})", self.e("str", d1)),
                _ => match self.place("[int]", true) {
                    Some(p) => format!("pop(mut {p})"),
                    None => "parse_int(\"5\")".into(),
                },
            },
            _ => self.e(ty, d),
        }
    }

    fn e(&mut self, ty: &'static str, d: usize) -> String {
        if self.r.n(5) < 3 || d == 0 {
            if let Some(p) = self.place(ty, false) {
                return p;
            }
        }
        match ty {
            "int" if d > 0 => match self.r.n(9) {
                0..=3 => format!("({} {} {})", self.e("int", d - 1), self.r.of(&["+", "-", "*", "/", "%", "+", "-"]), self.e("int", d - 1)),
                4 | 5 => {
                    let t = self.r.of(&["[int]", "[str]", "str", "[Bag]"]);
                    format!("len({})", self.e(t, d - 1))
                }
                6 => format!("-{}", self.e("int", d - 1)),
                _ => {
                    let fs: Vec<_> = self.fns.iter().filter(|f| f.ret == "int").cloned().collect();
                    if fs.is_empty() {
                        return "1".into();
                    }
                    let f = self.r.of(&fs);
                    self.call(&f, d - 1)
                }
            },
            "int" => self.r.of(&["0", "1", "2", "3", "7", "-1", "10", "0", "1", "9223372036854775807"]).into(),
            "bool" if d > 0 => match self.r.n(7) {
                0..=2 => format!("{} {} {}", self.e("int", d - 1), self.r.of(&["<", "<=", "==", "!=", ">", ">="]), self.e("int", d - 1)),
                3 => format!("({} {} {})", self.e("bool", d - 1), self.r.of(&["&&", "||"]), self.e("bool", d - 1)),
                4 => format!("!({})", self.e("bool", d - 1)),
                5 => format!("is_some({})", self.e("Option[int]", d - 1)),
                _ => {
                    let t = self.r.of(&["str", "[int]", "Bag", "Kind", "[str]", "Pair"]);
                    format!("({} == {})", self.e(t, d - 1), self.e(t, d - 1))
                }
            },
            "bool" => self.r.of(&["true", "false"]).into(),
            _ => self.fresh(ty, d),
        }
    }

    /// Only names, lengths and arithmetic, as contracts allow.
    fn fact(&mut self, extra: &[String]) -> String {
        let mut terms: Vec<String> = vec!["0".into(), "1".into(), "-1".into(), "5".into()];
        for v in &self.vars {
            match v.ty {
                "int" => terms.push(v.name.clone()),
                "Pair" => terms.push(format!("{}.a", v.name)),
                "[int]" | "[str]" | "str" | "[Bag]" => terms.push(format!("len({})", v.name)),
                _ => {}
            }
        }
        terms.extend(extra.iter().cloned());
        terms.extend(extra.iter().cloned());
        let (a, b, c) = (self.r.of(&terms), self.r.of(&terms), self.r.of(&terms));
        let op = self.r.of(&["<", "<=", "<=", ">=", ">=", "==", "!="]);
        let x = match self.r.n(4) {
            0 => format!("{a} {op} {b} {} {c}", self.r.of(&["+", "-", "*", "/", "%"])),
            _ => format!("{a} {op} {b}"),
        };
        if self.r.n(5) == 0 { format!("{x} {} {}", self.r.of(&["||", "&&", "==>"]), self.fact(extra)) } else { x }
    }

    fn block(&mut self, out: &mut String, depth: usize) {
        let n = self.vars.len();
        for _ in 0..1 + self.r.n(4) {
            self.stmt(out, depth);
        }
        self.vars.truncate(n);
    }

    fn stmt(&mut self, out: &mut String, d: usize) {
        self.n += 1;
        let id = self.n;
        match self.r.n(if d > 0 { 19 } else { 11 }) {
            0..=2 => {
                let t = self.r.of(TYPES);
                let x = self.owned(t, 2);
                let var = self.r.n(3) > 0;
                writeln!(out, "{} v{id}: {t} = {x}", if var { "var" } else { "let" }).unwrap();
                self.vars.push(V { name: format!("v{id}"), ty: t, can_change: var, local: true });
            }
            3 | 4 => {
                let t = self.r.of(TYPES);
                let x = self.owned(t, 2);
                if let Some(p) = self.place(t, true) {
                    writeln!(out, "{p} = {x}").unwrap();
                }
            }
            5 => {
                let x = self.e("int", 1);
                if let Some(p) = self.place("int", true) {
                    writeln!(out, "{p} {} {x}", self.r.of(&["+=", "-=", "*="])).unwrap();
                }
            }
            6 => {
                let t = self.r.of(&["int", "str", "Bag"]);
                let l = match t {
                    "int" => "[int]",
                    "str" => "[str]",
                    _ => "[Bag]",
                };
                let x = self.owned(t, 1);
                if let Some(p) = self.place(l, true) {
                    let i = self.e("int", 1);
                    match self.r.n(5) {
                        0..=2 => writeln!(out, "push(mut {p}, {x})"),
                        3 => writeln!(out, "insert(mut {p}, {i}, {x})"),
                        _ => writeln!(out, "let _ = remove(mut {p}, {i})"),
                    }
                    .unwrap();
                }
            }
            7 | 8 => {
                let f = self.fact(&[]);
                writeln!(out, "assert {f}").unwrap();
            }
            9 => {
                if self.loops > 0 && self.r.n(3) == 0 {
                    writeln!(out, "if {} {{ {} }}", self.e("bool", 1), self.r.of(&["break", "continue"])).unwrap();
                } else if let (Some(t), true) = (self.ret, self.r.n(2) == 0) {
                    let c = self.e("bool", 1);
                    let v = self.owned(t, 1);
                    writeln!(out, "if {c} {{ return {v} }}").unwrap();
                }
            }
            10 => {
                if let Some(p) = self.place("[int]", true) {
                    let (i, j) = (self.e("int", 1), self.e("int", 1));
                    writeln!(out, "swap(mut {p}, {i}, {j})").unwrap();
                }
            }
            11..=13 => {
                let c = self.e("bool", 2);
                writeln!(out, "if {c} {{").unwrap();
                self.block(out, d - 1);
                if self.r.n(2) == 0 {
                    writeln!(out, "}} else {{").unwrap();
                    self.block(out, d - 1);
                }
                writeln!(out, "}}").unwrap();
            }
            14 | 15 => {
                let (lo, hi) = (self.e("int", 0), self.e("int", 1));
                writeln!(out, "for i{id} in {lo}..{hi}").unwrap();
                self.vars.push(V { name: format!("i{id}"), ty: "int", can_change: false, local: false });
                for _ in 0..self.r.n(3) {
                    let f = self.fact(&[]);
                    writeln!(out, "    invariant {f}").unwrap();
                }
                writeln!(out, "{{\nif i{id} > 6 || i{id} < -6 {{ break }}").unwrap();
                self.loops += 1;
                self.block(out, d - 1);
                self.loops -= 1;
                writeln!(out, "}}").unwrap();
                self.vars.pop();
            }
            16 => {
                writeln!(out, "var w{id} = {}", self.r.n(6)).unwrap();
                self.vars.push(V { name: format!("w{id}"), ty: "int", can_change: false, local: false });
                writeln!(out, "while w{id} > 0").unwrap();
                for _ in 0..self.r.n(3) {
                    let f = self.fact(&[]);
                    writeln!(out, "    invariant {f}").unwrap();
                }
                writeln!(out, "{{\nw{id} -= 1").unwrap();
                self.loops += 1;
                self.block(out, d - 1);
                self.loops -= 1;
                writeln!(out, "}}").unwrap();
            }
            17 => {
                let (l, t) = self.r.of(&[("[int]", "int"), ("[str]", "str"), ("[Bag]", "Bag")]);
                let x = self.e(l, 1);
                writeln!(out, "for e{id} in {x} {{").unwrap();
                self.vars.push(V { name: format!("e{id}"), ty: t, can_change: false, local: false });
                self.loops += 1;
                self.block(out, d - 1);
                self.loops -= 1;
                self.vars.pop();
                writeln!(out, "}}").unwrap();
            }
            _ => {
                let x = if self.r.n(2) == 0 { self.owned("Kind", 1) } else { self.e("Kind", 1) };
                let keeps = x.starts_with("move");
                writeln!(out, "match {x} {{\nZero => {{").unwrap();
                self.block(out, d - 1);
                writeln!(out, "}}\nOne(n{id}) => {{").unwrap();
                self.vars.push(V { name: format!("n{id}"), ty: "int", can_change: false, local: false });
                self.block(out, d - 1);
                self.vars.pop();
                writeln!(out, "}}\nTwo(s{id}, l{id}) => {{").unwrap();
                self.vars.push(V { name: format!("s{id}"), ty: "str", can_change: false, local: keeps });
                self.vars.push(V { name: format!("l{id}"), ty: "[int]", can_change: false, local: keeps });
                self.block(out, d - 1);
                self.vars.truncate(self.vars.len() - 2);
                writeln!(out, "}}\n}}").unwrap();
            }
        }
    }

    fn params(&mut self, modes: &[&'static str]) -> (Vec<(&'static str, &'static str)>, String) {
        self.vars.clear();
        let mut ps = vec![];
        let mut text = vec![];
        for i in 0..self.r.n(4) {
            let (m, t) = (self.r.of(modes), self.r.of(TYPES));
            let name = format!("p{}_{i}", self.n);
            text.push(format!("{m}{name}: {t}"));
            self.vars.push(V { name, ty: t, can_change: m == "mut ", local: m == "move " });
            ps.push((m, t));
        }
        (ps, text.join(", "))
    }

    fn function(&mut self) -> String {
        self.n += 1;
        let name = format!("f{}", self.n);
        let (params, text) = self.params(&["", "", "mut ", "move "]);
        let ret = self.r.of(TYPES);
        let mut s = format!("fn {name}({text}) -> {ret}\n");
        if self.r.n(3) == 0 {
            writeln!(s, "    requires {}", self.fact(&[])).unwrap();
        }
        if self.r.n(2) == 0 {
            let all = self.vars.clone();
            // A `move` parameter may be gone at the end.
            self.vars.retain(|v| !v.local || v.ty == "int");
            let mut extra: Vec<String> = self.vars.iter().filter(|v| v.can_change).filter_map(|v| match v.ty {
                "int" => Some(format!("old({})", v.name)),
                "[int]" => Some(format!("old(len({}))", v.name)),
                _ => None,
            }).collect();
            extra.extend(match ret {
                "int" => Some("result".to_string()),
                "[int]" | "[str]" | "str" => Some("len(result)".into()),
                "Pair" => Some("result.b".into()),
                _ => None,
            });
            writeln!(s, "    ensures {}", self.fact(&extra)).unwrap();
            self.vars = all;
        }
        s += "{\n";
        self.ret = Some(ret);
        for _ in 0..2 + self.r.n(4) {
            self.stmt(&mut s, 2);
        }
        writeln!(s, "return {}\n}}", self.owned(ret, 2)).unwrap();
        self.ret = None;
        self.fns.push(F { name, params, ret });
        s
    }

    fn test(&mut self) -> String {
        self.n += 1;
        let name = format!("t{}", self.n);
        let (_, text) = self.params(&[""]);
        let mut s = format!("test \"{name}\"({text}) {{\n");
        for _ in 0..3 + self.r.n(5) {
            self.stmt(&mut s, 2);
        }
        s + "}\n"
    }
}

fn nemo(args: &[&str], cflags: &str) -> (String, String) {
    let mut c = Command::new(env!("CARGO_BIN_EXE_nemo"));
    c.args(args).env("NEMO_CFLAGS", cflags).env("ASAN_OPTIONS", "use_sigaltstack=0:exitcode=99");
    if !cflags.is_empty() {
        c.env("CC", "gcc");
    }
    let o = c.output().unwrap();
    (String::from_utf8_lossy(&o.stdout).into(), String::from_utf8_lossy(&o.stderr).into())
}

/// Every number after `"key":`.
fn numbers(json: &str, key: &str) -> Vec<usize> {
    json.split(&format!("\"{key}\":")).skip(1).filter_map(|s| s.split(|c: char| !c.is_ascii_digit()).next()?.parse().ok()).collect()
}

/// Contracts are about whole numbers of any size. Evaluating one can still
/// overflow or divide by zero, which only happens when it was not proved, or here.
fn in_contract(result: &str, src: &str) -> bool {
    let line = result.rsplit(".nemo:").next().and_then(|s| s.split(':').next()?.parse::<usize>().ok()).unwrap_or(0);
    let text = src.lines().nth(line.max(1) - 1).unwrap_or("").trim_start();
    (result.contains("does not fit") || result.contains("divided by zero")) && ["requires", "ensures", "invariant"].iter().any(|k| text.starts_with(k))
}

/// Returns (functions and tests kept, checks proved).
fn round(seed: u64, dir: &std::path::Path) -> (usize, usize) {
    let mut g = Gen { r: R(seed.wrapping_mul(0x9e3779b97f4a7c15) | 1), vars: vec![], fns: vec![], n: 0, ret: None, loops: 0 };
    let file = dir.join(format!("fuzz{seed}.nemo"));
    let path = file.to_str().unwrap();
    // Add blocks one group at a time, dropping those the compiler refuses.
    let mut good: Vec<String> = vec![SHARED.into()];
    for step in 0..14 {
        let fns = g.fns.len();
        let new = if step < 7 { g.function() } else { g.test() };
        good.push(new);
        std::fs::write(&file, good.concat()).unwrap();
        let (out, err) = nemo(&["check", "--json", path], "");
        assert!(!err.contains("panicked"), "the compiler crashed on {path}\n{err}");
        assert!(!out.contains("N0001"), "the generator made bad syntax: {path}\n{out}");
        if !out.starts_with("{\"ok\":true") {
            good.pop();
            g.fns.truncate(fns);
        }
    }
    std::fs::write(&file, good.concat()).unwrap();
    let (out, _) = nemo(&["check", "--json", path], "");
    let proved = out.matches("\"proved\":true").count();
    if good.iter().any(|b| b.starts_with("test")) {
        let s = seed.to_string();
        let (plain, err) = nemo(&["test", "--json", "--seed", &s, path], "");
        assert!(plain.starts_with("{\"tests\""), "no result for {path}\n{plain}{err}");
        let (kept, err) = nemo(&["test", "--json", "--keep-checks", "--seed", &s, path], "-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all");
        assert!(kept.starts_with("{\"tests\""), "no result for {path}\n{kept}{err}");
        for bad in ["PROVER BUG", "Sanitizer", "runtime error", "bug in nemo", "end of function"] {
            assert!(!kept.contains(bad) && !plain.contains(bad), "{bad} in {path}\n{kept}");
        }
        let (src, a, b) = (good.concat(), plain.split("{\"name\""), kept.split("{\"name\""));
        for (a, b) in a.zip(b).skip(1) {
            assert!(a == b || in_contract(b, &src), "leaving out proved checks changed the result of {path}\n{a}\n{b}");
        }
        assert!(!numbers(&kept, "cases").is_empty());
    }
    let _ = std::fs::remove_file(&file);
    (good.len() - 1, proved)
}

#[test]
fn proofs_and_memory_hold_for_random_programs() {
    let rounds: u64 = std::env::var("NEMO_FUZZ").ok().and_then(|n| n.parse().ok()).unwrap_or(12);
    let from: u64 = std::env::var("NEMO_FUZZ_FROM").ok().and_then(|n| n.parse().ok()).unwrap_or(1);
    let dir = std::env::temp_dir().join(format!("nemo-fuzz-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let next = std::sync::atomic::AtomicU64::new(from);
    let total = std::sync::Mutex::new((0, 0));
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism().map_or(2, |n| n.get()) {
            s.spawn(|| loop {
                let seed = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if seed >= from + rounds {
                    return;
                }
                let (n, p) = round(seed, &dir);
                let mut t = total.lock().unwrap();
                t.0 += n;
                t.1 += p;
            });
        }
    });
    let (blocks, proved) = *total.lock().unwrap();
    println!("{rounds} programs, {blocks} functions and tests, {proved} proved checks");
    assert!(blocks as u64 > rounds * 3, "the generator makes too few valid programs");
    let _ = std::fs::remove_dir_all(&dir);
}
