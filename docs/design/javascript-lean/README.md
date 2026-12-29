# Proving JavaScript behavior in Lean

[Quick start](../../../README.md) · [Source examples](../../../examples/) · [Lean implementation](../../../lean/) · [Rust driver](../../../src/)

**Does a function return the specified value or throw the specified exception for every admitted input, without touching external state?** We start with small pure functions in strict modules. Each certificate identifies the input domain, the allowed completions, and the link between source text and execution.

The detailed design notes are in Japanese. See the [initial brief](START-HERE.md), [semantics](semantics.md), [JSCert comparison](jscert.md), [rule inventory](rules.md), [harness](harness.md), [metrics](kpi.md), and [CI gates](ci.md).

## Checked results

| Stage | Scope | Evidence |
| --- | --- | --- |
| M0 | Handwritten BigInt expressions with short-circuit evaluation, division, and exceptions | [Core](../../../seed/Core.lean) and [checks](../../../seed/Check.lean) establish correspondence between execution and inference rules, an all-input proof, and a counterexample. |
| M1 | Every byte of [guarded.mjs](../../../examples/guarded.mjs) and its [independent contract](../../../examples/guarded.spec.json) | The [frontend](../../../lean/Frontend.lean) binds all declarations. [Replay](../../../lean/Replay.lean) checks their claims. The [driver](../../../src/inputs.rs) validates the saved inputs. |
| M2 primitives | [Unary modules, independent contracts and control flow](values.md) | The [file theorem](../../../lean/ValueFileClassification.lean) characterizes validity for all admitted inputs. [Replay](../../../lean/ValueReplay.lean) rechecks source, specifications, verdicts and exact budgets. The [suite](../../../examples/value-cases.json) checks 11 proofs and 2 refutations. |
| BigInt recursion | [Descending calls and exact quadratic specifications](descent.md) | The [source theorem](../../../lean/DescentCertificate.lean) covers the complete progression and identifies the earliest failed equality. |
| Test262 | [Pinned source files and modes](../../test262/coverage.md) | The [harness](../../../test262/README.md) rechecks complete sources in Lean, audits the proofs and compares the results with fresh Node.js realms. |
| M0 to M1 | Every expression and input in the seed language | [Embedding](../../../lean/Embedding.lean) proves `simulate`, `iff_exec`, and `jscert_and`. |

The first M1 example proves the contracts of the private helper `quotient` and the exported function `guarded`. It refutes `eager` with a checked `RangeError` at `0n`. A one-byte change invalidates the old bundle. [GitHub Actions](../../../.github/workflows/proof.yml) runs the serial checks on Ubuntu 24.04. Local checks also covered replaying a bundle created on macOS under Linux.

The active seed and fixtures live at the repository root in [seed](../../../seed/) and [examples](../../../examples/). The copies under this design directory preserve the initial handoff material.

## How the components fit together

```text
JavaScript source + independent contracts
                  |
        Lean source and contract readers
                  |
        declarations, scopes, and eligibility
                  |
        execution rules (Step) <--> evaluator (tick)
                  |                         |
        proofs for all inputs       finite comparisons
                  |                         |
        replayable certificates     reproducible differences
```

This project owns the JavaScript model, source reader, contract language, proofs, and differential tests. We pin the [16th edition of ECMA-262 (2025)](https://262.ecma-international.org/16.0/) as the specification reference. The [rule inventory](rules.md) records the scope of each implemented rule and separates proof evidence from observations.

The [compiler output plan](compiler-output.md) traces a working tsc-rs example and a proposed route from Touchstone's value analysis to verified JavaScript and individual Garnet optimizations. Type checking, type-level proofs, and emit records belong to `tsc-rs`. JavaScript verification works independently. An annotation or type assertion alone cannot establish a runtime precondition.

The original [step relation](https://github.com/kazhiramatsu/tsc-rs/blob/2e2ff88423a765813eccf43f0b59d90728904255/proofs/EcmaRules.lean), [evaluator](https://github.com/kazhiramatsu/tsc-rs/blob/2e2ff88423a765813eccf43f0b59d90728904255/proofs/EcmaInterpreter.lean), and [purity proofs](https://github.com/kazhiramatsu/tsc-rs/blob/2e2ff88423a765813eccf43f0b59d90728904255/proofs/EcmaPurity.lean) are useful references. Each port must separate TypeScript-specific dependencies, reprove its statement here, and pass shared positive and negative examples. Only proofs checked in this project count toward its metrics.

## Milestone criteria

| Stage | Language features | Evidence required to advance |
| --- | --- | --- |
| M0 | BigInts, short-circuiting, division, exceptions | A universal positive case and a checked counterexample, soundness, completeness, determinism, negative tests, and an axiom audit. |
| M1 | Single strict ES module, BigInts, booleans, parameters, local `const`, branches, direct calls, and returns | Read the [acceptance example](harness.md), enumerate all functions, prove termination, purity and results, replay the counterexample, reject tampering, and pass clean CI. |
| M2 | UTF-16 strings, nullish values, Numbers, well-founded recursion, optional TypeScript information | Check index bounds, NaN, signed zero, precision limits, inputs outside the declared types, and per-input termination bounds separately. |
| M3 | Environments, references, objects, and exception unwinding | Validate ordering and state at abrupt completion for getters, setters, inheritance, private elements, proxies, and `Object.assign`. Preserve earlier pure results. |
| M4 | Promises, `async`/`await`, generators, and async generators | Model queues and continuations. Check job order, rejection, resumption, and cleanup. State host fairness assumptions separately. |

For each new rule, record the specification section, inference rule, executable implementation, correspondence theorem, positive case, counterexample, unsupported input, and measurements. Report coverage against an explicit inventory. Syntax frequency alone cannot measure completion.
