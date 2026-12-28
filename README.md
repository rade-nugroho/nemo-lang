<p align="center">
  <img src="docs/logo/nemo-logo.png" alt="Nemo, an orange and white clownfish with curly braces for stripes" width="420">
</p>

# Nemo

Write it, prove what matters, run it fast.

Nemo is a small programming language that takes its ideas from Rust, Blood, Rattle and Go, and tries to close their gaps. It is meant to be equally clear to a person and to an AI agent.

- **Memory safety with no garbage collector and no lifetimes to write.**
- **Proofs where you want them.** A check that is proved disappears from the program. Any other check stays and runs.
- **A signature tells the truth.** `needs Files` is the only way a function can reach the file system.
- **Tasks that cannot get lost** and cannot race.
- **Answers for tools as well as people**: stable error codes, JSON, certain fixes, one layout.

> **Version 0.1, a first sketch.** The language will change. The compiler has not been verified or audited, so do not use it for anything that matters. [What works and what does not](docs/DESIGN.md#what-this-version-has) is written down.

## Try it

You need Rust (tested with 1.100), and clang or gcc. The compiler uses no other packages. Only Linux on x86-64 has been tested.

```sh
cargo build --release
export PATH="$PWD/target/release:$PATH"
nemo run examples/hello.nemo
```

```nemo
fn main() needs Console {
    Console.print("Halo dari Nemo!")
    for i in 1..4 {
        Console.print("{i} x {i} = {i * i}")
    }
}
```

```text
Halo dari Nemo!
1 x 1 = 1
2 x 2 = 4
3 x 3 = 9
```

## Prove it, or check it

`proved` means that the compiler must show, for every possible input, that no check in the function can fail:

```nemo
proved fn first_at_least(xs: [int], want: int) -> int
    ensures 0 <= result && result <= len(xs)
{
    var lo = 0
    var hi = len(xs)
    while lo < hi
        invariant 0 <= lo && lo <= hi && hi <= len(xs)
    {
        let mid = lo + (hi - lo) / 2
        if xs[mid] < want {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return lo
}
```

Write `(lo + hi) / 2` and it still passes, because a list can never be that long. Write `xs[hi]` and it does not compile. Without the word `proved`, the same function compiles either way, and what is not proved is checked while running.

It does not promise that a function ends, or that memory is enough.

## Give an agent only what it needs

```nemo
fn work(budget: int) -> Outcome needs Model, Workspace
```

This function can ask a model and use a workspace. It cannot print, open a file or read the clock, and neither can anything it calls. In a test, `provide` puts a pretend model and workspace in their place. The whole program is [examples/agent.nemo](examples/agent.nemo).

`needs` limits Nemo code. It is not a sandbox for other programs.

## Examples

Every output below is checked by the tests.

[search.nemo](examples/search.nemo): proofs, and property tests

```text
sorted:  [3, 7, 19, 25, 42]
largest: 42
first number of at least 20 is at place 3
```

[bank.nemo](examples/bank.nemo): contracts, and errors as values

```text
done
only 35 left
nobody here is called Bruce
Marlin: 70
Dory: 35
```

[agent.nemo](examples/agent.nemo): an agent that is refused one of its writes

```text
agent: wrote draft-reply
refused writes: 1
todo: answer Nemo
draft-reply: Hi Nemo, the reef is safe.
```

[workers.nemo](examples/workers.nemo): tasks and channels

```text
primes below 20000: 2262
that was quick
```

## Commands

| | |
|---|---|
| `nemo run PATH` | build and run |
| `nemo test PATH` | run tests; inputs of property tests are generated, and shrunk when they fail |
| `nemo check PATH` | find errors; `--checks` lists what is proved |
| `nemo build PATH` | make a program |
| `nemo fix PATH` | apply the fixes that are certain |
| `nemo fmt PATH` | lay out the source |
| `nemo api PATH` | signatures and contracts, without bodies |
| `nemo explain CODE` | explain an error |

## Work on Nemo

```sh
cargo test                                             # everything, about a minute
NEMO_FUZZ=200 cargo test --release --test fuzz         # more random programs
```

- [docs/DESIGN.md](docs/DESIGN.md): what Nemo takes from each language, what it leaves out and why, and what you have to trust
- [AGENTS.md](AGENTS.md): how to write Nemo, on one page

## Dalam bahasa Indonesia

Nemo adalah bahasa pemrograman kecil yang mengambil ide dari Rust, Blood, Rattle, dan Go, lalu mencoba menutup kelemahannya. Memori aman tanpa garbage collector, bukti matematis hanya di bagian yang kamu mau, dan setiap fungsi menuliskan apa saja yang boleh ia sentuh. Ini versi 0.1: contoh dan tesnya berjalan, tapi bahasanya masih akan berubah dan belum siap untuk produksi. Mulai dari `nemo run examples/hello.nemo`.

## Licence

[MIT](LICENSE)
