# javascript-lean

## What is javascript-lean?

javascript-lean uses Lean 4 to prove that **every function** in a supported JavaScript module, small npm package or bundled file meets its contract for **every allowed input**.

[Quick Start](#quick-start) · [Examples](#examples) · [Verification guide](docs/verification-guide.md) · [Test262 progress](#test262-proof-coverage) · [VS Code](editors/vscode/README.md)

## Why javascript-lean?

A function can accept a BigInt and still fail at `0n`. A caller can avoid that failure by guarding one call. javascript-lean lets you state the requirement once and prove that each reachable call respects it.

- **Check the JavaScript you ship.** Point the verifier at the emitted bytes, including private helpers. Keep the requirements in a separate contract.
- **Make assumptions visible.** Specify which inputs are allowed, which values a function must return and which exceptions it may throw. A caller must establish any stronger condition its callee requires.
- **Distinguish a failure from an open question.** A checked counterexample gives you an input to investigate. Unsupported syntax or a timeout leaves the claim open.

## Quick Start

Start with [rustup](https://rustup.rs/) and [elan](https://github.com/leanprover/elan) on your `PATH`. The example uses Rust 1.93.0 with Cargo and [Lean 4.37.1](lean-toolchain).

```sh
git clone https://github.com/kazhiramatsu/javascript-lean.git
cd javascript-lean
rustup toolchain install 1.93.0 --profile minimal
export RUSTUP_TOOLCHAIN=1.93.0
elan toolchain install leanprover/lean4:v4.37.1

./js-proof artifact verify examples/npm/emitted/share.mjs \
  examples/npm/emitted/share.contract.json --human
```

Expect `Verification succeeded` and exit code `0`. The first run fetches the locked Rust dependencies and builds the verifier. The example includes the emitted file, so verification needs no TypeScript compiler, bundler, Node.js or Python.

The emitted [share.mjs](examples/npm/emitted/share.mjs) defines two functions.

```js
var divide = (x) => 42n / x;
var share = (x) => x && divide(x);
```

The [contract](examples/npm/emitted/share.contract.json) allows `divide` to assume `x !== 0n`. It requires `share` to work for **all BigInts**. At zero, `&&` returns `0n` and skips the call. For every other BigInt, Lean checks the precondition and the integer quotient, including negative inputs.

## Examples

### Find the failing expression

```sh
./js-proof artifact verify examples/npm/failing/calls.mjs \
  examples/npm/failing/calls.contract.json --human
```

```text
error[call-precondition]  divide(0n) violates the argument contract
  --> examples/npm/failing/calls.mjs:6:23
   |
 6 |   return divide(1n) + divide(x);
   |                       ~~~~~~~~~  requires x !== 0n
```

The input is `total(0n)`. The first call is safe. Guarding the second call with `(x && divide(x))` preserves the required sum at zero. The [full diagnostic](examples/npm/README.md#read-a-counterexample) links to the [contract](examples/npm/failing/calls.contract.json#L9) and shows how to fix the call.

The terminal and [VS Code](editors/vscode/README.md) show English diagnostics with source ranges and related locations. Interactive verification defaults to excerpts (`--human`). Redirected output defaults to `--json`. Use `--lean-details` to inspect an internal proof failure.

### Verifying compiler output

```sh
./js-proof package verify examples/npm/guarded \
  --emitted examples/npm/emitted/ratio.mjs
```

This checks **both public paths** of the [package](examples/npm/guarded/package.json) and all its internal functions. It also compares the default route (`.`) with [one bundle](examples/npm/emitted/ratio.mjs). Two source files define `split`. The bundle renames one to `split2`. Lean checks that the renamed calls still reach the right functions. [Try another export or a tree-shaken build](examples/npm/README.md#compare-the-package-with-its-emitted-file).

### Check contracts across imports

```sh
dir=examples/esm/contracts
./js-proof linked verify "$dir/batch.mjs" "$dir/batch.spec.json" \
  "$dir/entry.mjs" "$dir/entry.spec.json" "$dir/math.mjs" "$dir/math.spec.json"
```

[`xs.map(guarded)`](examples/esm/contracts/batch.mjs) can receive an array of any length in the supported dense BigInt domain. The [wrapper](examples/esm/contracts/entry.mjs) protects the imported division. Passing `quotient` directly fails on `[0n]`. [Compare both proofs](docs/verification-guide.md#prove-an-imported-callback-for-a-dense-array).

## What sets javascript-lean apart?

- **The call itself is part of the contract.** A wrapper can produce exactly the expected exception and still [violate a helper's precondition](docs/verification-guide.md#check-contracts-across-imports). The diagnostic can trace that call back to the entry point.
- **State changes are observable.** [Flow](examples/flow/README.md) lets a proof describe the heap before and after a call. Examples follow [a closure's counter](examples/flow/Counter.lean) through any finite sequence of calls and [a write through a revocable proxy](examples/flow/Relay.lean) through both traps.
- **You can recheck the evidence.** [Save a bundle and replay it](docs/verification-guide.md#verify-a-file-and-replay-the-proof) with the same verifier revision. Bundles contain source and contracts. For package, artifact, linked and module graphs, pass `--source` to compare with current files. Otherwise those commands check the saved snapshot.

## Performance

The [release benchmark](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53302675736) ran on one Ubuntu 24.04 runner with Lean 4.37.1, one Lean thread and Rust 1.93.0. Each row measures one model build, one untimed warm-up and 20 verification and replay pairs. All 60 pairs agreed, including the expected counterexamples.

| Input | Build model | Verify · median / P95 | Replay · median / P95 |
| --- | ---: | ---: | ---: |
| [3 BigInt functions](examples/guarded.mjs) | 5.069 s | 1.730 / 1.840 s | 1.335 / 1.400 s |
| [7 primitive-value functions](examples/values.mjs) | 17.536 s | 2.040 / 2.198 s | 1.805 / 1.953 s |
| [1 recursive function](examples/stride.mjs) | 4.240 s | 0.833 / 0.885 s | 0.598 / 0.646 s |

A fresh CLI invocation also pays the model build cost. In a [separate Flow batch](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53301706265), 35 proofs shared one 291.2 s model build. The median per case after setup was **1.03 s**, with 331.7 s elapsed overall. These figures describe the supplied examples. Larger programs may take much longer.

[Method and reproduction](docs/benchmarks/cli.md) · [Raw timings](docs/benchmarks/cli.json) · [Test262 throughput and peak memory over time](docs/benchmarks/README.md)

## Compatibility & Limitations

The verifier implements **specific subsets of ECMAScript**. Choose a command by the kind of claim you need. A proof is relative to the model, the contract and the assumptions of that profile. A weak contract can be true even when a function fails to do what you intended.

| Goal | Command | Scope |
| --- | --- | --- |
| Prove a single file | [`verify`](docs/verification-guide.md#what-the-m1-proof-covers) | BigInts, booleans, local constants and acyclic calls |
| Check emitted JavaScript | [`artifact verify`](examples/npm/README.md#check-a-single-file) | Self-contained strict ES module, including supported arrow functions |
| Check an npm package | [`package verify`](examples/npm/README.md#input-boundary) | Explicit ESM exports and named relative imports, no external runtime dependencies |
| Check separate modules | [`linked verify`](docs/verification-guide.md#check-contracts-across-imports) | Named imports, direct calls and selected dense-array callbacks |
| Check module assertions | [`modules verify`](docs/verification-guide.md#verify-a-synchronous-module-graph) | Synchronous graphs, live imports and selected JSON modules |
| Prove primitive operations | [`values verify`](docs/verification-guide.md#verify-primitive-values) | Numbers including signed zero, UTF-16 strings, booleans, BigInts, `null` and `undefined` |
| Prove a recursive sum | [`descent verify`](docs/verification-guide.md#recursion-over-an-arithmetic-progression) | A BigInt progression with an exact transition count |
| Prove stateful code | [`flow`](examples/flow/README.md) | Selected loops, objects, exceptions, closures and calls through values |

The contract profiles use the [strict Module goal](docs/verification-guide.md#choose-the-module-goal) for `.js` and `.mjs`. CommonJS, arbitrary dependency resolution and general bundler optimizations such as inlining remain outside the package comparison. Callers outside the checked graph must satisfy the public preconditions.

### Test262 proof coverage

The long-term goal is to prove the expected outcome of every [TC39 Test262](https://github.com/tc39/test262) file. **50,750 of 54,112 files** currently have a Lean proof and a matching pinned engine observation in every required mode. [Disagreements and missing observations](docs/test262/differences.md) remain pending. Each test checks a concrete case. A contract can quantify over infinitely many inputs.

The [full history](docs/test262/coverage.md#history) starts with the [first run](https://github.com/kazhiramatsu/javascript-lean/commit/91e0993d95abdcd6e54548f98126c94c911d80c8) on December 27, 2026 (JST). The graphs give each milestone equal space.

[![Test262 files proved from the starting baseline through the latest milestone, with remaining counts by section](docs/test262/progress.svg)](docs/test262/coverage.md)

[![Lean proofs and matching engine results for each outcome](docs/test262/outcomes.svg)](docs/test262/coverage.md#expected-outcomes)

How many of these files also have a [derivation on the shared Flow machine](examples/flow/README.md#test262-script-agreement)? Of the 45,996 credited files past parsing, **35,074** have one. This subset includes module resolution. Each file counts once in overall coverage. [How the overlap is counted](test262/README.md#composed-executions)

[![Proved Test262 files with a second derivation on the Flow machine](docs/test262/composition.svg)](docs/test262/coverage.md#composed-executions)

[Outcomes](docs/test262/coverage.md#expected-outcomes) · [Module evidence](docs/test262/coverage.md#module-evidence) · [Coverage by area](docs/benchmarks/areas.md) · [All files](docs/test262/coverage.md) · [Counts as JSON](docs/test262/summary.json)

## How it works

1. The Rust driver snapshots your files. A Lean reader checks the supported syntax and resolves names against the supplied modules. Verification does not execute the submitted JavaScript.
2. The [execution rules](lean/Machine.lean) describe how expressions and statements step. [Flow](docs/verification-guide.md#composing-proofs-across-statements) carries the heap, call context and completion from one operation to the next, including effects before an exception.
3. Lean checks the proof or a concrete counterexample. For the contract commands, exit `0` means the claims were proved, `1` reports a checked counterexample and `2` means verification is incomplete. A tool error also returns `2`.

[`flow parse`](examples/flow/README.md#find-an-input-error) reads and links sources without proving behavior. `flow init` writes a template. `flow infer` derives behavior for a BigInt fragment. `flow check` proves total correctness, `flow partial` allows nontermination and `flow refute` checks a counterexample.

**Only use reviewed Lean code.** `flow check`, `flow partial`, `flow refute` and `flow batch` run supplied Lean files with your permissions and no sandbox.

### Bringing the models together

The [JSCert port](jscert/STATUS.md) connects specialized Test262 rules to reusable semantics. The solid line counts registered profiles with a Lean theorem connecting an observation to a shared rule. Several profiles can use the same judgment. The dashed line counts each distinct judgment once when it has at least one such theorem.

[![Registrations with a local proof and distinct judgments covered since the first model inventory](docs/benchmarks/models.svg)](docs/benchmarks/models.md)

Each theorem has its own assumptions. Composing two rules also requires the first result to meet the next rule's preconditions. [Inspect the evidence and full history](docs/benchmarks/models.md).

## Development & License

The [GitHub Actions workflow](.github/workflows/proof.yml) checks the Rust driver, proof replay, negative cases, editor diagnostics and [Test262](test262/README.md). The [JSCert replay](.github/workflows/jscert.yml) and [Coq checks](.github/workflows/coq.yml) run separately. The [verification guide](docs/verification-guide.md#reproduce-the-checks) lists the extra tools for development.

[Design notes](docs/design/javascript-lean/README.md) · [Compiler integration](docs/verification-guide.md#verifying-compiler-output) · [Proof assumptions](docs/design/javascript-lean/semantics.md) · [CI results](https://github.com/kazhiramatsu/javascript-lean/actions)

This repository does not currently specify a project-wide license. See the separate notices for [JSCert](jscert/LICENSE-JSCert), the [seed model](seed/LICENSE-JSCert) and [ICU calendar data](docs/icu-calendar-license.txt).
