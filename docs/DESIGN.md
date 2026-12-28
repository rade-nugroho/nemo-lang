# Nemo: design

Nemo starts from one request: take the strengths of Rust, Blood, Rattle and Go, close their weaknesses, and be flexible enough to suit both AI agents and people.

This document says what that means in practice. The strengths and weaknesses below come from the four projects' own documents and source code, each with a link to the exact line and version. **How Nemo handles them is a proposal**, and so is every choice in this document that is not a quote. The open ones are listed at [the end](#choices-to-confirm).

Four words say where each point stands:

- **now**: it works in this first version.
- **partly**: some of it works now; the text says what is missing.
- **later**: designed for, not built.
- **conflict**: it pulls against another strength on the list. [Conflicts](#where-the-strengths-fight-each-other) says how Nemo settles it and what that costs.

No language can have all the strengths of these four in full, because some exclude each other. Nothing is dropped in silence: where Nemo gives something up, the tables say so.

## The idea in one page

1. **Values have one owner, and there are no lifetimes to write.** References exist only as parameters, loop variables and `match` names. They cannot be stored or returned, so there is nothing to annotate and nothing to collect.
2. **Calls show what they do to their arguments.** `f(x)` reads, `f(mut x)` may change, `f(move x)` gives away, `f(copy x)` hands over a second value.
3. **Signatures show what a function can reach.** `needs Files, Clock` is the complete list. Without `needs`, a function cannot touch the outside world.
4. **Contracts are optional, and proofs are as strong as you ask for.** Write no contract and every risky operation is checked while running. Write one, and the compiler removes each check it can prove. Mark a function `proved`, and it must prove them all.
5. **Tasks cannot get lost.** They live in a `scope` that waits for them, and cannot change what another task reads.
6. **Every tool answer is meant for a program as well as a person.** Stable codes, exact positions, fixes that can be applied, one layout for all source.

## Rust

Version [rust-lang/rust@78d83d0e10c4](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/README.md) (1.103.0).

| Strength | Source | Nemo | How |
|---|---|---|---|
| Fast, memory-efficient, no garbage collector | [README.md:24](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/README.md#L24) | **now** | Compiled to native code; memory is freed when its owner goes away. |
| Memory safety through ownership | [README.md:26](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/README.md#L26), [borrow-check.md:3](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/src/doc/rustc-dev-guide/src/borrow-check.md#L3) | **now** | Move, use-after-move, aliasing and borrow rules in `src/own.rs`. |
| Thread safety | [README.md:26](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/README.md#L26) | **now** | A value a task may change cannot be reached by anyone else until its `scope` ends. |
| Great diagnostics | [README.md:28](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/README.md#L28) | **now** | Code, position, help, and a fix where only one is right. |
| Formatter and build tool in the box | [README.md:28](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/README.md#L28) | **partly** | `nemo fmt`, `build`, `test` are in the one program. No packages, linter or editor support yet. |
| Machine-readable messages | [json.md:3](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/src/doc/rustc/src/json.md#L3) | **now** | `--json` on `check`, `test` and `api`. |
| Generics and traits specialised at compile time | [monomorph.md:17](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/src/doc/rustc-dev-guide/src/backend/monomorph.md#L17) | **conflict** | Built-in generic types only (lists, `Option`, `Result`, `Chan`). See [fast code against fast builds](#fast-code-against-fast-builds). |
| Control over memory layout, drivers, embedded | [README.md:24](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/README.md#L24) | **conflict** | None. See [full control against no unsafe code](#full-control-against-no-unsafe-code). |

| Weakness | Source | Nemo | How |
|---|---|---|---|
| Lifetime parameters have to be learned and written | [lifetime-parameters.md](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/src/doc/rustc-dev-guide/src/borrow-check/region-inference/lifetime-parameters.md) | **now** | They do not exist. The price is that a struct cannot hold a reference. |
| Fast programs "at the cost of compile time" | [monomorph.md:22](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/src/doc/rustc-dev-guide/src/backend/monomorph.md#L22) | **partly** | Small programs check in milliseconds. Large ones are not measured, and there is no incremental build yet. |
| Overflow checks can be off, and depend on the build | [index.md:479](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/src/doc/rustc/src/codegen-options/index.md#L479) | **now** | There is one meaning. An overflow check goes away only if it is proved. |
| `unwrap` may panic, "its use is generally discouraged" | [option.rs:977](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/library/core/src/option.rs#L977) | **now** | There is no `unwrap`. Use `match` or `?`. |
| Contracts are unstable and internal | [contracts.rs:1](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/library/core/src/contracts.rs#L1) | **now** | `requires`, `ensures` and `invariant` are ordinary syntax. |
| Threads can be detached | [thread/mod.rs:46](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/library/std/src/thread/mod.rs#L46) | **now** | Every task belongs to a `scope`. |
| Deadlocks | [mutex.rs:207](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/library/std/src/sync/poison/mutex.rs#L207) | **partly** | No locks to misuse. If every task waits, the program stops and says where. A deadlock among some of the tasks is not found while others still run. |
| Safe code may leak memory | [mem/mod.rs:87](https://github.com/rust-lang/rust/blob/78d83d0e10c4c51ac7ece97f9594c9570d2f5113/library/core/src/mem/mod.rs#L87) | **now** | There is no shared ownership and no `forget`, so a value cannot be left behind while the program runs normally. |
| A signature does not say whether a function reads files or the clock | our reading: there is no notation for it | **now** | `needs`. |

## Blood

Version [anomalyco/blood@339c55a01a3b](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/README.md).

| Strength | Source | Nemo | How |
|---|---|---|---|
| Ownership without lifetime syntax or collector | [README.md:29](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/README.md#L29), [ownership.md:3](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/docs/guide/ownership.md#L3) | **partly** | Same goal, simpler rule. Blood can return a view and works out its origin; Nemo cannot return one. |
| `needs` and `fails` in signatures | [effects.md:5](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/docs/guide/effects.md#L5) | **now** | `needs` for services. Failures are the `Result` type, so there is one way to fail. |
| `provide` swaps the outside world, in tests too | [effects.md:13](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/docs/guide/effects.md#L13) | **now** | Any struct can stand in for a service. `examples/agent.nemo` does it. |
| Random tests that shrink and can be replayed | [testing.md:14](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/docs/guide/testing.md#L14) | **now** | `test "name"(xs: [int])`, shrinking for every type, `--seed` to repeat. |
| Structured concurrency, siblings cancelled on failure | [concurrency.md:12](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/docs/guide/concurrency.md#L12) | **partly** | `scope` waits. A failed check stops the whole program. Cancelling and timeouts: later. |
| Virtual time for tests | [concurrency.md:5](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/docs/guide/concurrency.md#L5) | **partly** | A test can provide its own `Clock`. No deterministic scheduler yet. |
| Checked arithmetic | [traps.md:19](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/docs/guide/traps.md#L19) | **now** | Add, subtract, multiply, divide, remainder, negate. |
| Checks and tests reuse earlier results | [README.md:25](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/README.md#L25) | **later** | Functions are checked one at a time from signatures alone, which is what an incremental build needs. |
| Model checking | [README.md:28](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/README.md#L28) | **later** | |
| Small WebAssembly, many libraries, user interfaces | [README.md:33](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/README.md#L33) | **later** | Five services and 18 built-in functions today. |
| Output for tools, and a guide for agents in the repository | [SKILL.md:144](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/skills/blood/SKILL.md#L144) | **now** | `--json`, `nemo explain`, `nemo api`, and [AGENTS.md](../AGENTS.md). |

| Weakness | Source | Nemo | How |
|---|---|---|---|
| The ownership checker "still accepts some unsafe programs" | [SECURITY.md:28](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/.github/SECURITY.md#L28) | **partly** | Far fewer rules, tested with random programs under memory checkers. That is evidence, not proof; see [what to trust](#what-you-have-to-trust). |
| Contracts "are checked while the program runs. They are not proofs." | [SECURITY.md:31](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/.github/SECURITY.md#L31) | **now** | Checked by proof first, while running only if that fails. |
| Integer conversions wrap silently | [traps.md:20](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/docs/guide/traps.md#L20) | **now** | One integer type, no conversions that lose anything. Smaller types: later, always checked. |
| No imports, full paths everywhere | [language.md:3](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/docs/guide/language.md#L3) | **later** | One program is one folder with one set of names. Modules come with packages. |
| No `dyn`, associated types or generic trait methods | [traps.md:41](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/docs/guide/traps.md#L41) | **later** | Nemo has fewer still. Services cover the main use of `dyn`. |
| Closures that capture cannot be stored | [ownership.md:32](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/docs/guide/ownership.md#L32) | **later** | No closures at all today. |
| Default map has a predictable hash | [blood-defaults.md:10](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/docs/blood-defaults.md#L10) | **later** | No maps yet. The default will be seeded. |
| Unaudited cryptography | [SECURITY.md:38](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/.github/SECURITY.md#L38) | **now** | None is included, and none will be written here. |
| Early pre-alpha, no backward compatibility | [README.md:20](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/README.md#L20) | **conflict** | True of Nemo as well, more so. See [stability against a young language](#stability-against-a-young-language). |
| Windows is experimental | [README.md:59](https://github.com/anomalyco/blood/blob/339c55a01a3b1da9f54e72ed541ffbfc04a33a9f/README.md#L59) | **later** | Developed and tested on Linux x86-64 only. |

## Rattle

Version [anthropics/rattle@3237c1496bb7](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md).

| Strength | Source | Nemo | How |
|---|---|---|---|
| Proofs reach the bytes of the program | [README.md:10](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md#L10) | **conflict** | Not in Nemo. See [proof to the last byte against a small toolchain](#proof-to-the-last-byte-against-a-small-toolchain). |
| Overflow, index and division are proof obligations with no run-time cost | [GUIDE.md:199](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#L199) | **partly** | The same obligations, for the ones the prover can settle. The others keep their check instead of blocking the build. |
| `never_panics` and `total` | [GUIDE.md:93](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#L93) | **partly** | `proved fn` rules out failing checks. It does not show that the function ends. |
| Full functional correctness | [README.md:10](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md#L10) | **conflict** | Numbers, lengths and fields only. See [strong proofs against proofs anyone can read](#strong-proofs-against-proofs-anyone-can-read). |
| Values must be used up by default | [GUIDE.md:217](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#L217) | **partly** | A `Result` or `Option` cannot be ignored. Types that must be finished, such as a transaction: later. |
| Building without proofs, for speed | [GUIDE.md:33](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#L33) | **now** | Not needed as a mode: unproved code keeps its checks. |
| A written list of what is trusted | [THREAT_MODEL.md:23](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md#L23) | **now** | [Below](#what-you-have-to-trust). `nemo check --checks` lists each check as proved or not. |
| Fast verified backend, self-hosted | [README.md:12](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md#L12) | **later** | Speed comes from the C compiler, which is not verified. |

| Weakness | Source | Nemo | How |
|---|---|---|---|
| Without proofs, "even safe code can corrupt memory" | [rattle/README.md:42](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#L42) | **now** | Without proofs, checks stay. No build mode turns them off. |
| Contracts are hard to read without knowing the proof language | [README.md:82](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md#L82) | **now** | A contract is an ordinary Nemo condition. There are no proof scripts. |
| Effects have no single system | [README.md:81](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md#L81) | **now** | `needs`. |
| Building takes four to six hours; the first check about 5 minutes | [rattle/README.md:31](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#L31), [rattle/README.md:38](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#L38) | **now** | `cargo build` takes seconds and needs no other package. |
| Only x86-64 Linux | [README.md:87](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md#L87) | **partly** | The generated C is portable in principle. Only x86-64 Linux is tested. |
| No package registry, needs Bazel | [README.md:90](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md#L90) | **partly** | No Bazel, but no packages either. |
| No line information for debuggers | [GUIDE.md:283](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#L283) | **partly** | Every failed check names file, line and column. Debuggers see the generated C. |
| Stack and heap may run out in a verified program | [THREAT_MODEL.md:15](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md#L15) | **later** | The same in Nemo, even for a `proved fn`. Running out stops the program cleanly. |
| A promise about foreign code is an axiom | [THREAT_MODEL.md:45](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md#L45) | **now** | There is no foreign code to make promises about. |
| The front end "silently miscompiles some programs" | [THREAT_MODEL.md:63](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md#L63) | **partly** | Nemo's compiler can be wrong too. `--keep-checks` keeps every proved check, so that a wrong proof shows up as a failure. |
| Not maintained, not audited | [README.md:3](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md#L3), [README.md:6](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md#L6) | **partly** | Not audited either. |

## Go

Version [golang/go@9affd0ffedd8](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/README.md) (language 1.28).

| Strength | Source | Nemo | How |
|---|---|---|---|
| Easy to build simple, reliable, efficient software | [README.md:3](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/README.md#L3) | **now** | Small on purpose: one kind of loop over numbers, one over lists, `while`, `if`, `match`. |
| Memory is managed for you | [go_spec.html:16](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/doc/go_spec.html#L16) | **conflict** | By ownership instead of a collector. See [ease of a collector against no pauses](#ease-of-a-collector-against-no-pauses). |
| Goroutines and channels | [proc.go:25](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/src/runtime/proc.go#L25) | **partly** | `spawn` and `chan`, with typed, bounded channels. Each task is a system thread, so thousands, not millions. |
| One format for all code | [doc.go:6](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/src/cmd/gofmt/doc.go#L6) | **now** | `nemo fmt` has no options. |
| Compatibility kept for years | [godebug.md:14](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/doc/godebug.md#L14) | **conflict** | See [stability against a young language](#stability-against-a-young-language). |
| Tests, fuzzing, profiler and race detector included | [pprof.go:113](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/src/runtime/pprof/pprof.go#L113), [go_mem.html:54](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/doc/go_mem.html#L54) | **partly** | Tests and generated inputs are built in. Races are ruled out by the ownership rules. No profiler. |
| Large standard library | our reading of `src/` | **later** | |

| Weakness | Source | Nemo | How |
|---|---|---|---|
| The collector stops the world, briefly, and slows writes while it runs | [mgc.go:26](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/src/runtime/mgc.go#L26), [mgc.go:8](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/src/runtime/mgc.go#L8) | **now** | No collector. |
| `nil` pointers crash the program | [go_spec.html:5394](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/doc/go_spec.html#L5394) | **now** | There is no `nil`. A missing value is an `Option`. |
| Overflow wraps silently | [go_spec.html:5121](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/doc/go_spec.html#L5121) | **now** | It stops the program, or is proved impossible. |
| Data races are possible, and only a detector run finds them | [go_mem.html:54](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/doc/go_mem.html#L54) | **now** | They do not compile. |
| Goroutines can leak; the program does not wait for them | [go_spec.html:8505](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/doc/go_spec.html#L8505), [pprof.go:113](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/src/runtime/pprof/pprof.go#L113) | **now** | `scope` waits. |
| Sending on or closing a closed channel panics | [go_spec.html:7615](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/doc/go_spec.html#L7615) | **partly** | Closing twice is harmless. Sending on a closed channel still stops the program. |
| Missing fields quietly get a zero value | [go_spec.html:3267](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/doc/go_spec.html#L3267) | **now** | Every field must be given. |
| Errors are ordinary values that nothing forces you to look at | our reading: the language has no rule for it | **now** | Ignoring a `Result` is an error, unless you write `let _ =`. |
| No enums with contents, no complete `match` | our reading of [go_spec.html](https://github.com/golang/go/blob/9affd0ffedd88def8409d99a04ac54a53fec1dc1/doc/go_spec.html) | **now** | Both. |
| Contracts, proofs, effects | our reading: none of them exist | **now** | See above. |

## Where the strengths fight each other

Each of these is a real choice. The resolution is our proposal.

### Ease of a collector against no pauses

Go frees the programmer from thinking about memory, and pays with a collector. Rust, Blood and Rattle have no collector, and pay with rules.

**Proposal:** ownership, with the fewest rules that work. References cannot be stored, so there are no lifetimes and no rule about how long a reference lasts beyond "until the call, loop or `match` ends".

**Cost:** graphs and caches need indexes into a list instead of pointers, and some code has to say `copy`. For code that serves requests or drives an agent this is rarely felt. For a compiler or a game engine it is.

### Strong proofs against proofs anyone can read

Rattle can prove almost anything, in a proof language that takes real study. Go has no proofs and takes an afternoon.

**Proposal:** proofs are optional for each function, and automatic or nothing. The prover knows whole numbers, lengths and fields. There is no proof script to write: if a proof fails, the check stays in the program, or in a `proved fn` the build fails and names what is missing.

**Cost:** "this list is sorted" or "nothing was lost" cannot be proved, only tested. A property test fills the gap, with less certainty.

### Proof to the last byte against a small toolchain

Rattle's promise covers the bytes of the program. That needs a formal model of the processor and hours of build time.

**Proposal:** compile through C with an ordinary C compiler. It gives good machine code, a small compiler that a person can read, and a path to other processors.

**Cost:** Nemo's prover, its code generator, its runtime and the C compiler all have to be trusted. `proved` in Nemo is a weaker word than `verified` in Rattle. If this matters, use Rattle.

### Fast code against fast builds

Rust makes a copy of a generic function for each type. That is fast to run and slow to build.

**Proposal, for later:** user generics share one compiled body by default, and the release build makes copies only where it pays. Today only the built-in types are generic, so the question is open.

### Full control against no unsafe code

Rust can write a driver because it lets you step outside the rules.

**Proposal:** Nemo has no `unsafe` and no calls to C. If they come, they come as separate packages that a program must name, so that "this program contains no unsafe code" stays easy to see.

**Cost:** no operating systems, drivers or bindings to C libraries today. Rust is the right tool there.

### Background work against tasks that cannot leak

Go lets any function start work that outlives it.

**Proposal:** a task must be inside a `scope`. Long-running work gets its scope near `main`, and others reach it through a channel.

**Cost:** a function cannot quietly start something in the background. We count that as a gain.

### Flexible against one way to do it

A language that accepts every style is hard to read for people and easy to get wrong for a model.

**Proposal:** be flexible in *how strict* the code is, and strict in *how it looks*. The same function can start as a sketch, gain a contract, and end as `proved`, without being rewritten. But there is one layout, one way to fail and one way to pass an argument.

### Stability against a young language

Go's promise is worth a lot, and a language in its first week cannot make it.

**Proposal:** no promise before 1.0. Error codes keep their meaning from now on, and a change of syntax should come with a rule for `nemo fix`. At 1.0, Go's promise.

## For AI agents and for people

The claim is that the same choices help both. An agent writes quickly, sees only part of the code, and cannot be trusted with more power than its task needs. A person reviews what it wrote, often in a hurry. Both need short feedback and code whose surface tells the truth.

| Choice | Why an agent needs it | Why a person needs it | State |
|---|---|---|---|
| Everything a function can reach, change and take is in its signature | Can use a function without loading its body into its context | Can review a change by its signatures | **now** |
| `nemo api` prints signatures and contracts without bodies | The smallest useful summary of a code base | An overview | **now** |
| `--json` with stable codes and byte positions | No guessing from prose | Editors can use it | **now** |
| `nemo fix` applies only fixes that are certain | One command fewer to think about | No surprises | **now** |
| `nemo fix` **never** adds a missing `needs`, and never silences an ignored error | Cannot widen its own powers, or hide a failure, by running a tool | Both are always a visible change made on purpose | **now** |
| `provide` replaces any service | Can be run against a pretend world, with its real code | Tests need no network | **now** |
| Contracts are checked by proof, then while running | A wrong guess is caught by the compiler, with the line | States the intent, which tests only imply | **now** |
| Property tests shrink to the smallest failing input, and repeat with a seed | A short, exact counterexample | The same | **now** |
| One layout, no shadowing, no hidden conversions | Fewer ways to write the same thing, so fewer mistakes | Easier to read | **now** |
| Limits on time, memory and calls for a block of code | A budget it cannot exceed | A cap on cost | **later** |
| Permissions narrower than a service, such as one folder | Least power | Easier to approve | **later** (today: write a service that only allows that, as `examples/agent.nemo` does) |

`needs` limits what *Nemo code* can do. It is not a sandbox: an agent that may run other programs, or edit `main`, can go around it.

## Low and steady latency

Nemo aims at low latency that stays the same from one request to the next:

- **now**: native code, no collector, memory freed at a known place, bounded channels that push back instead of growing.
- **now**: proved checks cost nothing. The rest cost a compare and a branch.
- **not yet**: tasks are system threads behind one lock, and memory comes from the C library. Both are simple and correct, and both will show up in the slowest requests of a busy server.

One measurement, not a benchmark suite: counting primes below 5,000,000 twenty times ([bench/](../bench)) took about 0.5 s in Nemo, 0.55 s in Rust with overflow checks on, and 0.9 s in Go. That is one small loop on one shared machine (clang 18, rustc 1.100, Go 1.27, three runs each). It shows that the checks are cheap here. It says nothing about servers, large programs or worst-case latency, which have not been measured.

A language can only lower the time spent in the program. Time spent on the network, or waiting for other machines to agree, stays.

## What this version has

**Works, with tests:** `int`, `bool`, `str`, lists, structs, enums, `Option`, `Result`, functions, `if`, `while`, `for`, `match`, `?`, ownership and borrowing, contracts and proofs, services, tasks, channels, tests with generated inputs, text with `{values}` in it, and the commands `run`, `test`, `check`, `build`, `fix`, `fmt`, `api`, `explain`.

**Designed, not built:** floating point, maps, smaller integers, user generics, methods outside services, closures, modules and packages, cancelling and timeouts, light tasks, a network service, incremental builds, editor support, WebAssembly, Windows and macOS.

**Known limits:**

- `proved` means: no check in this function can fail. It does not mean that the function ends, or that memory and stack suffice.
- Contracts are about whole numbers of any size. If one has to be evaluated while running and overflows, or divides by zero, the program stops.
- The prover gives up on multiplication of two unknowns, beyond the sign, and on anything about the contents of lists and text.
- A failed check ends the program. There is no way to catch it, and memory is left to the system.
- Two elements of one list cannot be passed as `mut` to the same call; `swap` covers the common case.

## What you have to trust

Nothing here is formally verified. A wrong answer from any of these could break the promises above:

- `src/own.rs`: the ownership rules.
- `src/prove.rs` and `src/solve.rs`: what counts as proved.
- `src/cgen.rs`: the C it writes. `src/runtime.c` and `src/native.c`: the runtime.
- The C compiler and the C library.

What supports them today:

- `tests/nemo.rs` checks 37 wrong programs against the error they must get, and the exact output of every example.
- `src/solve.rs` compares the solver with brute force on small random problems.
- `tests/fuzz.rs` writes random valid programs with random contracts, and runs each one twice: normally, and with every proved check kept, under AddressSanitizer and UndefinedBehaviorSanitizer. A failing proved check, a memory error, or a different result fails the test. The last long run before this version: 300 programs with 2,424 functions and tests and 23,676 proved checks, without a failure. Earlier runs found real mistakes, including a contract that divided by zero and still counted as proved.
- We planted three mistakes in the prover to see whether the random tests notice. They caught two within 40 programs. They missed the third, a wrong sign for the remainder of a negative number, so `tests/nemo.rs` now checks that directly.
- All five examples run clean under AddressSanitizer, UndefinedBehaviorSanitizer and ThreadSanitizer.

## Code and licences

All code in this repository was written for Nemo. Nothing was copied from the four projects; ideas and quotes are linked. If code is ever reused, their licences travel with it: Rust is MIT or Apache-2.0, Blood is MIT, Rattle is Apache-2.0 with a NOTICE file, Go is BSD-style.

## Choices to confirm

These shape the language most, and are the cheapest to change now.

1. **Ownership without a collector**, and references that cannot be stored. The alternative is a collector and simpler code, at the price of pauses.
2. **Proofs optional for each function.** The alternatives are proofs everywhere, as in Rattle, or none.
3. **`needs` in every signature that reaches the outside world**, never added by a tool.
4. **Compiling through C.** The alternatives are LLVM directly, or our own backend.
5. **No unsafe code and no calls to C** until packages exist.
6. **What comes next.** We suggest maps, modules, and an HTTP service, in that order, because an agent or a small server needs those first.
