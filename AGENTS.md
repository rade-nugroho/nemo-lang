# Writing Nemo

One page for anyone, person or model, who writes Nemo code. `nemo explain CODE` has more on any error.

## The loop

1. `nemo api PATH` shows what exists: signatures and contracts, no bodies.
2. `nemo check --json PATH` finds errors. Apply the certain fixes with `nemo fix PATH`.
3. `nemo test --json PATH` runs the tests. To repeat a failure, pass its `seed` back with `--seed`.
4. `nemo fmt PATH`.

If `check` says that a service is missing (N0401), do not just add `needs`. First ask whether this function should have that power. `nemo fix` never adds it.

## The language

```nemo
// Fields and variants are separated by commas.
struct Fish { name: str, age: int }

enum Shape {
    Dot,
    Circle(int),
}

// A plain parameter only reads. `mut` may change it, `move` takes it.
fn birthday(mut f: Fish)
    requires f.age < 1000
    ensures f.age == old(f.age) + 1
{
    f.age += 1
}

fn area(s: Shape) -> int {
    match s {
        Dot => { return 0 }
        Circle(r) => { return 3 * r * r }
    }
}

// `?` passes a failure on.
fn load(path: str) -> Result[int, str] needs Files {
    let text = Files.read(path)?
    match parse_int(trim(text)) {
        Some(n) => { return Ok(n) }
        None => { return Err("{path} is not a number") }
    }
}

fn main() needs Console, Files {
    var f = Fish { name: "Nemo", age: 1 }
    birthday(mut f)
    Console.print("{f.name} is {f.age}, a circle is {area(Shape.Circle(2))}")
    match load("missing.txt") {
        Ok(n) => { Console.print("{n}") }
        Err(why) => { Console.print("no number: {why}") }
    }
}

test "a birthday adds one"(age: int)
    requires 0 <= age && age < 100
{
    var f = Fish { name: "x", age: age }
    birthday(mut f)
    assert f.age == age + 1
}
```

- Types: `int` (64 bits), `bool`, `str`, `nothing`, `[T]`, `Option[T]`, `Result[T, E]`, `Chan[T]`. There are no floats, maps, closures or modules yet.
- `let` is fixed and `var` can change. A name cannot hide another.
- Say `mut`, `move` or `copy` where you call, not only where you declare.
- References cannot be stored or returned. Return an index or a `copy`.
- Numbers never wrap. An overflow, a bad index and a division by zero stop the program.
- `scope { spawn f(x) }` waits for its tasks. They talk through `chan[int](8)`, `send`, `recv` and `close`.
- Built in: `len push pop insert remove swap take is_some is_none is_ok is_err send recv close split slice trim parse_int`.

## Proofs

`proved fn` must prove all its checks. If a proof fails:

- say what the caller has to guarantee with `requires`
- give each loop an `invariant` that holds before the first round and after every round
- write the step in between as an `assert`

The prover knows whole numbers, lengths and fields. It does not know what is in a list or a text: test that instead. `nemo check --checks` shows each check and whether it is proved.

## This repository

`src/lex.rs`, `parse.rs`, `check.rs` (types and services), `own.rs` (ownership), `solve.rs` and `prove.rs` (proofs), `cgen.rs` (C), `runtime.c`, `native.c` (services and tests), `fmt.rs`.

A change to `own.rs`, `prove.rs`, `solve.rs` or `cgen.rs` can break the safety of every program. Run `NEMO_FUZZ=100 cargo test --release --test fuzz` after one.
