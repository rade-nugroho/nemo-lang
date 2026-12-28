//! `nemo`: the compiler and its tools in one program.

mod ast;
mod cgen;
mod check;
mod diag;
mod fmt;
mod lex;
mod own;
mod parse;
mod prove;
mod solve;

use ast::{Program, TypeKind};
use diag::{quote, Diag, Source};
use std::path::{Path, PathBuf};
use std::process::{exit, Command, ExitStatus};

const HELP: &str = "nemo: write it, prove what matters, run it fast

  nemo run PATH.. [-- ARGS]    build and run
  nemo test PATH.. [--only TEXT] [--seed N]
                               run the tests; inputs of property tests are generated
  nemo check PATH.. [--checks] find errors; --checks lists what is proved and what is checked while running
  nemo build PATH.. [-o FILE]  make a program (--emit-c: show the C instead)
  nemo fix PATH..              apply the fixes the compiler is sure about
  nemo fmt PATH.. [--check]    lay out the source
  nemo api PATH..              list types, services and signatures, without bodies
  nemo explain CODE            explain an error code

A PATH is a .nemo file or a folder of them. Files given together form one program.
check, test and api take --json. --keep-checks keeps even proved checks in the program.";

/// File 0 is the prelude.
struct Unit {
    srcs: Vec<Source>,
    prog: Program,
    info: check::Info,
    proof: prove::Proof,
    diags: Vec<Diag>,
}

impl Unit {
    fn ok(&self) -> bool {
        !self.diags.iter().any(|d| d.error)
    }
}

fn fail(msg: impl std::fmt::Display) -> ! {
    eprintln!("nemo: {msg}");
    exit(2)
}

fn sources(paths: &[String]) -> Vec<Source> {
    let mut files: Vec<PathBuf> = vec![];
    for p in paths {
        if Path::new(p).is_dir() {
            let dir = std::fs::read_dir(p).unwrap_or_else(|e| fail(format!("{p}: {e}")));
            let mut found: Vec<_> = dir.flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|e| e == "nemo")).collect();
            found.sort();
            files.extend(found);
        } else {
            files.push(p.into());
        }
    }
    if files.is_empty() {
        fail("give at least one .nemo file");
    }
    let mut srcs = vec![Source { name: "prelude.nemo".into(), text: include_str!("prelude.nemo").into() }];
    for f in files {
        let text = std::fs::read_to_string(&f).unwrap_or_else(|e| fail(format!("{}: {e}", f.display())));
        srcs.push(Source { name: f.display().to_string(), text });
    }
    srcs
}

fn compile(srcs: Vec<Source>) -> Unit {
    let mut u = Unit { srcs, prog: Program::default(), info: Default::default(), proof: Default::default(), diags: vec![] };
    for (i, s) in u.srcs.iter().enumerate() {
        if let Err(d) = lex::lex(&s.text, i).and_then(|l| parse::parse(&l.toks, &mut u.prog)) {
            u.diags.push(d);
        }
    }
    if u.ok() {
        (u.info, u.diags) = check::check(&u.prog);
    }
    if u.ok() {
        u.diags.extend(own::check(&u.prog, &u.info));
    }
    if u.ok() {
        let (proof, diags) = prove::prove(&u.prog, &u.info, &u.srcs);
        u.proof = proof;
        u.diags.extend(diags);
    }
    u.diags.sort_by_key(|d| (d.span.file, d.span.lo));
    u
}

fn report(u: &Unit) {
    for d in &u.diags {
        eprintln!("{}", d.render(&u.srcs));
    }
    if !u.ok() {
        let n = u.diags.iter().filter(|d| d.error).count();
        eprintln!("{n} error{}", if n == 1 { "" } else { "s" });
    }
}

fn cmd_check(u: &Unit, json: bool, list: bool) {
    let checks: Vec<_> = u.proof.checks.values().filter(|c| c.span.file > 0).collect();
    let proved = checks.iter().filter(|c| c.ok).count();
    if json {
        let ds: Vec<_> = u.diags.iter().map(|d| d.json(&u.srcs)).collect();
        let cs: Vec<_> = checks
            .iter()
            .map(|c| {
                let s = &u.srcs[c.span.file];
                let (l, col) = s.line_col(c.span.lo);
                format!("{{\"file\":{},\"line\":{l},\"col\":{col},\"check\":{},\"proved\":{}}}", quote(&s.name), quote(&c.what), c.ok)
            })
            .collect();
        println!("{{\"ok\":{},\"diagnostics\":[{}],\"checks\":[{}]}}", u.ok(), ds.join(","), cs.join(","));
        return;
    }
    report(u);
    if !u.ok() {
        return;
    }
    if list {
        let mut cs = checks.clone();
        cs.sort_by_key(|c| (c.span.file, c.span.lo));
        for c in cs {
            let s = &u.srcs[c.span.file];
            let (l, col) = s.line_col(c.span.lo);
            println!("{}:{l}:{col}: {}: {}", s.name, if c.ok { "proved" } else { "checked while running" }, c.what);
        }
    }
    println!("ok: {proved} of {} checks proved, {} stay in the program", checks.len(), checks.len() - proved);
}

fn cmd_api(u: &Unit, json: bool) {
    let mut items = vec![];
    for t in &u.prog.types {
        items.push((if matches!(t.kind, TypeKind::Struct(_)) { "struct" } else { "enum" }, &t.name, t.span));
    }
    for s in &u.prog.services {
        items.push(("service", &s.name, s.span));
    }
    for i in &u.prog.impls {
        items.push(("impl", &i.svc, i.span));
    }
    for f in &u.prog.fns {
        items.push(("fn", &f.name, f.sig));
    }
    items.sort_by_key(|i| (i.2.file, i.2.lo));
    let rows: Vec<_> = items
        .iter()
        .map(|(kind, name, span)| {
            let s = &u.srcs[span.file];
            let (line, _) = s.line_col(span.lo);
            let text = s.text[span.lo..span.hi].trim_end();
            if json {
                format!("{{\"kind\":\"{kind}\",\"name\":{},\"file\":{},\"line\":{line},\"text\":{}}}", quote(name), quote(&s.name), quote(text))
            } else {
                format!("// {}:{line}\n{text}\n", s.name)
            }
        })
        .collect();
    if json {
        println!("{{\"items\":[{}]}}", rows.join(","));
    } else {
        print!("{}", rows.join("\n"));
    }
}

/// Apply every fix that does not overlap another; repeat, since one can uncover the next.
fn cmd_fix(paths: &[String]) -> i32 {
    let mut fixed = 0;
    for _ in 0..50 {
        let u = compile(sources(paths));
        let mut fixes: Vec<_> = u.diags.iter().filter_map(|d| d.fix.clone()).filter(|f| f.span.file > 0).collect();
        fixes.sort_by_key(|f| (f.span.file, f.span.lo));
        fixes.dedup_by(|b, a| b.span.file == a.span.file && b.span.lo < a.span.hi.max(a.span.lo + 1));
        if fixes.is_empty() {
            report(&u);
            println!("applied {fixed} fix{}", if fixed == 1 { "" } else { "es" });
            return !u.ok() as i32;
        }
        let mut texts: std::collections::BTreeMap<usize, String> = Default::default();
        for f in fixes.iter().rev() {
            texts.entry(f.span.file).or_insert_with(|| u.srcs[f.span.file].text.clone()).replace_range(f.span.lo..f.span.hi, &f.text);
            fixed += 1;
        }
        for (i, t) in texts {
            write(&u.srcs[i].name, &t);
        }
    }
    fail("the fixes keep changing each other; this is a bug in nemo")
}

fn cmd_fmt(paths: &[String], only_check: bool) -> i32 {
    let mut code = 0;
    for (i, s) in sources(paths).iter().enumerate().skip(1) {
        match fmt::format(&s.text, i) {
            Err(d) => {
                eprint!("{}", Diag { span: diag::Span { file: 0, ..d.span }, ..d }.render(std::slice::from_ref(s)));
                code = 1;
            }
            Ok(t) if t == s.text => {}
            Ok(t) => {
                println!("{}", s.name);
                if only_check {
                    code = 1;
                } else {
                    write(&s.name, &t);
                }
            }
        }
    }
    code
}

fn write(path: &str, text: &str) {
    std::fs::write(path, text).unwrap_or_else(|e| fail(format!("{path}: {e}")));
}

fn cc(c: &str, out: &Path) {
    let src = out.with_extension("c");
    write(&src.display().to_string(), c);
    let names = std::env::var("CC").map(|c| vec![c]).unwrap_or(vec!["clang".into(), "gcc".into(), "cc".into()]);
    let extra = std::env::var("NEMO_CFLAGS").unwrap_or_default();
    for name in &names {
        let r = Command::new(name)
            .args(["-std=gnu11", "-O2", "-w", "-pthread", "-fwrapv", "-fno-strict-aliasing", "-fstack-clash-protection"])
            .args(extra.split_whitespace())
            .arg("-o")
            .arg(out)
            .arg(&src)
            .output();
        match r {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => fail(format!("{name}: {e}")),
            Ok(r) if r.status.success() => {
                let _ = std::fs::remove_file(&src);
                return;
            }
            Ok(r) => fail(format!("the C compiler refused nemo's output; this is a bug in nemo\n{}", String::from_utf8_lossy(&r.stderr))),
        }
    }
    fail("no C compiler found; install clang or gcc, or set CC")
}

/// Run a fresh program from a private folder, and remove it afterwards.
fn run(c: &str, args: &[String]) -> i32 {
    let dir = std::env::temp_dir().join(format!("nemo-{}-{:x}", std::process::id(), std::time::UNIX_EPOCH.elapsed().map_or(0, |d| d.as_nanos())));
    std::fs::create_dir(&dir).unwrap_or_else(|e| fail(format!("{}: {e}", dir.display())));
    let exe = dir.join("program");
    cc(c, &exe);
    let r = Command::new(&exe).args(args).status();
    let _ = std::fs::remove_dir_all(&dir);
    r.map_or_else(|e| fail(e), code)
}

fn code(s: ExitStatus) -> i32 {
    s.code().unwrap_or(101)
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let rest = match args.iter().position(|a| a == "--") {
        Some(i) => {
            let r = args.split_off(i);
            r[1..].to_vec()
        }
        None => vec![],
    };
    let mut flag = |name: &str| {
        let n = args.len();
        args.retain(|a| a != name);
        args.len() < n
    };
    let (json, keep, list) = (flag("--json"), flag("--keep-checks"), flag("--checks"));
    let (only_check, emit) = (flag("--check"), flag("--emit-c"));
    let mut opt = |name: &str| {
        let i = args.iter().position(|a| a == name)?;
        if i + 1 == args.len() {
            fail(format!("{name} needs a value"));
        }
        args.remove(i);
        Some(args.remove(i))
    };
    let (out, seed, only) = (opt("-o"), opt("--seed"), opt("--only"));
    if let Some(a) = args.iter().find(|a| a.starts_with('-') && *a != "--help" && *a != "-h") {
        fail(format!("unknown option {a}\n\n{HELP}"));
    }
    let Some((cmd, paths)) = args.split_first() else {
        println!("{HELP}");
        return;
    };
    let load = || {
        let u = compile(sources(paths));
        if !u.ok() {
            if json {
                cmd_check(&u, true, false);
            } else {
                report(&u);
            }
            exit(1);
        }
        for d in u.diags.iter().filter(|_| !json) {
            eprintln!("{}", d.render(&u.srcs));
        }
        u
    };
    let program = |u: &Unit| {
        match u.prog.fns.iter().find(|f| f.name == "main") {
            None => fail("this program has no `fn main()`; use `nemo test` or `nemo check`"),
            Some(_) => cgen::generate(&u.prog, &u.info, &u.proof, &u.srcs, false, keep),
        }
    };
    exit(match cmd.as_str() {
        "check" => {
            let u = compile(sources(paths));
            cmd_check(&u, json, list);
            !u.ok() as i32
        }
        "run" => run(&program(&load()), &rest),
        "build" => {
            let c = program(&load());
            if emit {
                print!("{c}");
            } else {
                let name = out.unwrap_or_else(|| Path::new(&paths[0]).file_stem().map_or("program".into(), |s| s.to_string_lossy().into()));
                cc(&c, Path::new(&name));
            }
            0
        }
        "test" => {
            let u = load();
            let mut args = vec![];
            for (k, v) in [("--seed", seed), ("--only", only)] {
                if let Some(v) = v {
                    args.extend([k.to_string(), v]);
                }
            }
            if json {
                args.push("--json".into());
            }
            run(&cgen::generate(&u.prog, &u.info, &u.proof, &u.srcs, true, keep), &args)
        }
        "fix" => cmd_fix(paths),
        "fmt" => cmd_fmt(paths, only_check),
        "api" => {
            cmd_api(&load(), json);
            0
        }
        "explain" => match paths.first().and_then(|c| diag::CODES.iter().find(|d| d.0 == c)) {
            Some((code, title, text)) => {
                println!("{code}: {title}\n\n{text}");
                0
            }
            None => {
                diag::CODES.iter().for_each(|d| println!("{}  {}", d.0, d.1));
                !paths.is_empty() as i32
            }
        },
        "help" | "--help" | "-h" => {
            println!("{HELP}");
            0
        }
        c => fail(format!("unknown command {c}\n\n{HELP}")),
    })
}
