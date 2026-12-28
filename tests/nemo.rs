//! Runs the real `nemo` program: what it accepts, refuses, prints and fixes.

use std::path::PathBuf;
use std::process::Command;

fn nemo(args: &[&str]) -> (Option<i32>, String, String) {
    let o = Command::new(env!("CARGO_BIN_EXE_nemo")).current_dir(env!("CARGO_MANIFEST_DIR")).args(args).output().unwrap();
    (o.status.code(), String::from_utf8(o.stdout).unwrap(), String::from_utf8(o.stderr).unwrap())
}

fn file(name: &str, text: &str) -> PathBuf {
    let p = std::env::temp_dir().join(format!("nemo-test-{}-{name}.nemo", std::process::id()));
    std::fs::write(&p, text).unwrap();
    p
}

/// The error codes `nemo check` gives, in order.
fn codes(name: &str, text: &str) -> Vec<String> {
    let p = file(name, text);
    let (_, out, err) = nemo(&["check", "--json", p.to_str().unwrap()]);
    let _ = std::fs::remove_file(p);
    assert!(err.is_empty(), "{name}: {err}");
    out.split("\"code\":\"").skip(1).map(|s| s[..5].to_string()).collect()
}

fn run(name: &str, text: &str) -> (Option<i32>, String, String) {
    let p = file(name, text);
    let r = nemo(&["run", p.to_str().unwrap()]);
    let _ = std::fs::remove_file(p);
    r
}

const EXAMPLES: &[(&str, &str)] = &[
    ("hello", "Halo dari Nemo!\n1 x 1 = 1\n2 x 2 = 4\n3 x 3 = 9\n"),
    ("search", "sorted:  [3, 7, 19, 25, 42]\nlargest: 42\nfirst number of at least 20 is at place 3\n"),
    ("bank", "done\nonly 35 left\nnobody here is called Bruce\nMarlin: 70\nDory: 35\n"),
    ("agent", "agent: wrote draft-reply\nrefused writes: 1\ntodo: answer Nemo\ndraft-reply: Hi Nemo, the reef is safe.\n"),
    ("workers", "primes below 20000: 2262\nthat was quick\n"),
];

#[test]
fn examples_print_what_the_readme_says() {
    let readme = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/README.md")).unwrap();
    for (name, want) in EXAMPLES {
        let path = format!("examples/{name}.nemo");
        assert_eq!(nemo(&["run", &path]), (Some(0), want.to_string(), String::new()), "{name}");
        assert_eq!(nemo(&["fmt", "--check", &path]).0, Some(0), "{name} is not formatted");
        assert!(readme.contains(want), "the output of {name} in the README is old");
    }
}

#[test]
fn the_code_in_agents_md_works() {
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/AGENTS.md")).unwrap();
    let code = text.split("```nemo\n").nth(1).unwrap().split("```").next().unwrap();
    let p = file("agents-md", code);
    let path = p.to_str().unwrap();
    assert_eq!(nemo(&["run", path]).1, "Nemo is 2, a circle is 12\nno number: missing.txt: No such file or directory\n");
    assert_eq!(nemo(&["test", path]).0, Some(0));
    assert_eq!(nemo(&["fmt", "--check", path]).0, Some(0));
    let _ = std::fs::remove_file(p);
}

#[test]
fn example_tests_pass_with_and_without_proved_checks() {
    for name in ["search", "bank", "agent", "workers"] {
        let path = format!("examples/{name}.nemo");
        for extra in [&[][..], &["--keep-checks"]] {
            let (code, out, err) = nemo(&[&["test", &path][..], extra].concat());
            assert_eq!(code, Some(0), "{name}\n{out}{err}");
        }
    }
}

const REJECTED: &[(&str, &str)] = &[
    ("N0001", "fn main( { }"),
    ("N0101", "fn f() -> int { return y }"),
    ("N0101", "enum E { A, B }\nfn f() -> E { return A }"),
    ("N0102", "fn f() -> int { return true }"),
    ("N0102", "fn f(a: int, b: str) -> bool { return a == b }"),
    ("N0103", "fn g(mut x: int) { x += 1 }\nfn f() { var a = 1\n g(a) }"),
    ("N0104", "fn f(x: Option[int]) -> int { match x { Some(n) => { return n } } }"),
    ("N0105", "fn f() { let a = 1\n if a == 1 { let a = 2\n assert a == 2 } }"),
    ("N0106", "struct Node { next: Option[Node] }"),
    ("N0107", "fn f(x: int) -> int { if x > 0 { return 1 } }"),
    ("N0108", "fn g() -> int { return 1 }\nfn f() requires g() == 1 { }"),
    ("N0109", "fn f() { break }"),
    ("N0201", "fn f(xs: [int]) -> [int] { let ys = [1]\n var zs = [2]\n zs = ys\n return move zs }"),
    // Ownership: gone on one path, gone in an earlier round, two views of one value.
    ("N0202", "fn eat(move xs: [int]) { }\nfn f(c: bool) -> int { let a = [1]\n if c { eat(move a) }\n return len(a) }"),
    ("N0202", "fn eat(move xs: [int]) { }\nfn f() { let a = [1]\n for i in 0..2 { eat(move a) } }"),
    ("N0203", "fn f(xs: [int]) { push(mut xs, 1) }"),
    ("N0203", "fn f() { let a = 1\n a = 2 }"),
    ("N0204", "fn g(mut a: [int], b: [int]) { }\nfn f() { var a = [1]\n g(mut a, a) }"),
    ("N0204", "struct P { x: [int], y: [int] }\nfn g(mut a: [int], mut b: [int]) { }\nfn f(mut p: P) { g(mut p.x, mut p.x) }"),
    ("N0205", "fn f() { var a = [[1]]\n for x in a { push(mut a, [2]) } }"),
    ("N0205", "enum E { L([int]), N }\nfn f() { var e = E.L([1])\n match e { L(xs) => { e = E.N\n assert len(xs) == 1 } N => { } } }"),
    ("N0205", "fn add(mut x: int) { x += 1 }\nfn f() { var a = 1\n scope { spawn add(mut a)\n a = 3 } }"),
    ("N0205", "fn add(mut x: int) { x += 1 }\nfn f() { var a = 1\n scope { spawn add(mut a)\n spawn add(mut a) } }"),
    ("N0206", "struct P { x: [int] }\nfn f(p: P) -> [int] { return move p.x }"),
    ("N0301", "fn f() -> Option[int] { return Some(1) }\nfn g() { f() }"),
    // Capabilities: a function cannot reach a service that its signature hides.
    ("N0401", "fn f() { Console.print(\"hi\") }"),
    ("N0401", "fn g() needs Files { let _ = Files.read(\"x\") }\nfn f() { g() }"),
    ("N0402", "fn f() needs Clock { }"),
    ("N0403", "fn use_it(xs: [int]) { }\nfn f() { scope { let a = [1]\n spawn use_it(a) } }"),
    ("N0501", "proved fn f(x: int) -> int { return x + 1 }"),
    ("N0501", "proved fn f(xs: [int], i: int) -> int requires i >= 0 && i <= len(xs) { return xs[i] }"),
    ("N0501", "proved fn f(n: int) -> int ensures 5 % n >= 0 { return n }"),
    ("N0501", "proved fn f(n: int) -> int ensures result >= 0 { return n % 3 }"),
    ("N0501", "proved fn f(n: int) -> int ensures result <= n { return n / 2 }"),
    ("N0501", "proved fn f(n: int) -> int requires n >= 0 && n < 100 ensures result == n { var a = 0\n for i in 0..n { a = i }\n return a }"),
    ("N0502", "fn g() { }\nproved fn f() { g() }"),
    ("N0504", "fn f() -> int { let a = [1]\n return a[1] }"),
];

#[test]
fn wrong_programs_are_refused_with_the_right_code() {
    for (i, (want, text)) in REJECTED.iter().enumerate() {
        let got = codes(&format!("reject{i}"), text);
        assert_eq!(got.first().map(String::as_str), Some(*want), "{text}\n{got:?}");
        assert_eq!(nemo(&["explain", want]).0, Some(0), "{want} has no explanation");
    }
}

#[test]
fn accepted_near_misses() {
    for (i, text) in [
        "fn eat(move xs: [int]) { }\nfn f(c: bool) -> int { var a = [1]\n if c { eat(move a)\n a = [2] }\n return len(a) }",
        "struct P { x: [int], y: [int] }\nfn g(mut a: [int], mut b: [int]) { }\nfn f(mut p: P) { g(mut p.x, mut p.y) }",
        "fn eat(move xs: [int]) { }\nfn f() { for i in 0..2 { let a = [i]\n eat(move a) } }",
        "proved fn mid(a: int, b: int) -> int requires 0 <= a && a <= b ensures a <= result && result <= b { return a + (b - a) / 2 }",
        "proved fn fill(mut xs: [int], v: int) ensures len(xs) == old(len(xs)) { let n = len(xs)\n for i in 0..n invariant len(xs) == n { xs[i] = v } }",
    ]
    .iter()
    .enumerate()
    {
        assert_eq!(codes(&format!("accept{i}"), text), [""; 0], "{text}");
    }
}

#[test]
fn a_failing_check_stops_the_program() {
    for (i, (body, want)) in [
        ("var x = 9223372036854775807\n for i in 0..len(a) { x += 1 }", "does not fit in 64 bits"),
        ("Console.print(\"{a[len(a)]}\")", "outside a length of 1"),
        ("Console.print(\"{1 / (len(a) - 1)}\")", "divided by zero"),
        ("assert len(a) == 2", "`len(a) == 2` does not hold"),
        ("Console.print(\"{half(len(a))}\")", "even"),
        ("let c = chan[int](1)\n let _ = recv(c)", "every task is waiting"),
        ("Console.print(\"{deep(0)}\")", "stack"),
    ]
    .iter()
    .enumerate()
    {
        let text = format!("fn half(n: int) -> int\n    requires n % 2 == 0\n{{ return n / 2 }}\nfn deep(n: int) -> int {{ if n < 0 {{ return 0 }}\n return 1 + deep(n + 1) }}\nfn main() needs Console, Args {{\n let a = Args.all()\n Console.print(\"start\")\n {body}\n}}");
        let p = file(&format!("trap{i}"), &text.replace("len(a)", "count(a)").replace("a[count(a)]", "[7][count(a)]").replace("fn half", "fn count(a: [str]) -> int { return len(a) + 1 }\nfn half"));
        let (code, out, err) = nemo(&["run", p.to_str().unwrap()]);
        let _ = std::fs::remove_file(p);
        let want = want.replace("len(a)", "count(a)").replace("even", "n % 2 == 0");
        assert_eq!((code, out.as_str()), (Some(101), "start\n"), "{body}\n{err}");
        assert!(err.contains(&want) && (err.contains(".nemo:") || want == "stack"), "{body}\n{err}");
    }
}

#[test]
fn a_failing_property_is_shrunk_and_can_be_repeated() {
    let p = file("shrink", "fn biggest(xs: [int]) -> int { var m = 0\n for x in xs { if x > m { m = x } }\n return m }\ntest \"biggest is one of them\"(xs: [int]) { var found = len(xs) == 0\n for x in xs { if x == biggest(xs) { found = true } }\n assert found }");
    let path = p.to_str().unwrap();
    let first = nemo(&["test", "--seed", "7", path]);
    assert_eq!(first.0, Some(1));
    // `biggest` is wrong for lists of negative numbers only.
    assert!(first.1.contains("with xs = [-1]"), "{}", first.1);
    assert_eq!(first, nemo(&["test", "--seed", "7", path]));
    let _ = std::fs::remove_file(p);
}

#[test]
fn fixes_are_applied_and_enough() {
    let p = file("fix", "enum E { A, B([int]) }\nfn f() -> E {\n    let xs = [1]\n    return B(xs)\n}\n");
    let path = p.to_str().unwrap();
    assert_ne!(nemo(&["check", path]).0, Some(0));
    assert_eq!(nemo(&["fix", path]).0, Some(0));
    assert_eq!(nemo(&["check", path]).0, Some(0), "{}", std::fs::read_to_string(&p).unwrap());
    let _ = std::fs::remove_file(p);
}

#[test]
fn fix_never_adds_a_capability_or_drops_an_error() {
    for text in ["fn f() {\n    Console.print(\"hi\")\n}\n", "fn f() needs Files {\n    Files.write(\"a\", \"b\")\n}\n"] {
        let p = file("cap", text);
        nemo(&["fix", p.to_str().unwrap()]);
        assert_eq!(std::fs::read_to_string(&p).unwrap(), text);
        let _ = std::fs::remove_file(p);
    }
}

#[test]
fn api_shows_what_a_function_may_do() {
    let (code, out, _) = nemo(&["api", "examples/agent.nemo"]);
    assert_eq!(code, Some(0));
    assert!(out.contains("needs Model, Workspace"), "{out}");
}

#[test]
fn services_can_be_replaced() {
    let (code, out, err) = run(
        "provide",
        "struct Loud { lines: int }
impl Console for Loud {
    fn print(line: str) { self.lines += 1 }
    fn read() -> Option[str] { return None }
}
fn greet() needs Console { Console.print(\"hi\") }
fn main() needs Console {
    var loud = Loud { lines: 0 }
    provide Console = mut loud { greet()\n greet() }
    Console.print(\"{loud.lines}\")
}",
    );
    assert_eq!((code, out.as_str(), err.as_str()), (Some(0), "2\n", ""));
}
