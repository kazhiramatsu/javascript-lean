# javascript-lean

Verify every function in a small JavaScript module against a separate contract in Lean 4. The verifier reads the source and the contract, checks every declaration including private helpers, and proves a result for **every input allowed by each contract**. When it can disprove a claim, it reports an input and a checked result or exception.

[Example module](examples/guarded.mjs) · [Contract](examples/guarded.spec.json) · [Design and roadmap](docs/design/javascript-lean/README.md) · [CI workflow](.github/workflows/proof.yml)

## A guard that changes the result

```js
function quotient(x) {
  return 42n / x;
}

export function guarded(x) {
  return x && quotient(x);
}

export function eager(x) {
  return 42n / x;
}
```

The two exported functions have the same contract. Both must return `0n` at zero and the integer quotient of `42n / x` elsewhere.

| Function | Admitted inputs | Checked verdict |
| --- | --- | --- |
| `quotient(x)` | Nonzero BigInts | **Proved**. Division truncates toward zero. |
| `guarded(x)` | All BigInts | **Proved**. Zero skips the call. Every call meets the helper's precondition. |
| `eager(x)` | All BigInts | **Refuted**. At `0n` the function throws `RangeError` instead of returning `0n`. |

## Run the example

Use Lean 4.37.1 and Rust 1.93.0 with Cargo. The first run fetches the dependencies pinned in `Cargo.lock`. Verification and replay run without Node.js, Python, TypeScript, or an external JavaScript parser. The commands below use `jq` to select fields from the JSON reports.

```sh
./js-proof suite --manifest examples/cases.json --json > report.json
jq '{ok, kpi, decidedRate}' report.json
```

The **suite passes** because it expects two proofs and a counterexample. The **file is refuted** because one function violates its contract. Only the suite reads the expected verdicts.

## Verify a file and replay the proof

```sh
work=$(mktemp -d)
./js-proof verify examples/guarded.mjs --spec examples/guarded.spec.json \
  --bundle "$work/proof" > "$work/verify.json" || test "$?" = 1
./js-proof replay "$work/proof" > "$work/replay.json" || test "$?" = 1
jq '.claims[] | {functionId, verdict, stepBound, witness}' "$work/replay.json"
```

Both commands return `1` for this example. A bundle must use a new directory. **It contains the source and contract**, so share it only with people who may read those files. Replay compares every byte with the current inputs and rechecks the evidence in Lean. If you move the files, pass `--source FILE.mjs --spec FILE.json` to `replay`.

| Exit code | Meaning for `verify` and `replay` |
| --- | --- |
| `0` | Every function satisfies its contract. |
| `1` | Lean checked a counterexample. |
| `2` | An input is unsupported, a claim is undecided, evidence mismatched, or a tool failed. This takes precedence over `1`. |

Use `--budget 1` with `verify` to try a small step limit. Exhausting a budget leaves the result undecided.

## What the M1 proof covers

The current source profile supports a single strict ASCII ES module, BigInts, booleans, parameters, leading local `const` declarations, a final `return`, conditional expressions, selected operators, and direct acyclic calls. Guarantees assume the declared argument count, types, and preconditions.

The [Lean frontend](lean/Frontend.lean) consumes the entire source, checks that function names and contract entries match exactly, and validates parameter order, scopes, and the call graph. The [replay checker](lean/Replay.lean) requires a [claim](lean/Certificate.lean) for each declaration under the [execution rules](lean/Machine.lean). For the example, `Checked.file_result` rules out a proof of all the contracts together. A [separate theorem](tests/Guarded.lean) checks the calls skipped by short-circuit evaluation.

Rust starts Lean with `-j1` in an isolated directory, treats warnings as errors, and checks theorem types and axiom dependencies. The audit allows only propositional extensionality (`propext`). The guarantee is relative to the modeled semantics. Equivalence to a production engine, preservation by a TypeScript compiler, and full ECMAScript conformance remain outside this result.

## Work in progress · JavaScript values

The [M2 value model](docs/design/javascript-lean/values.md) adds UTF-16 strings, Numbers, `null`, `undefined`, and optional and nullish expressions. Its Lean proofs cover all admitted inputs, including signed zeros and isolated surrogate code units. A read that could invoke an inherited getter leaves the pure fragment. M2 has its own reader and test harness. The default `js-proof verify` command still targets M1.

```sh
node tests/values.mjs | jq '{syntax, numbers, order, text, controls}'
```

## Reproduce the checks

The seed and differential tests require Node.js 25.2.1. The full CI script also uses Bash, `jq`, rustfmt, and Clippy.

```sh
# M0 checks a handwritten AST and reports its results separately.
node --test --test-concurrency=1 seed/measure.test.mjs
node seed/check.mjs > m0.json

# Compare with fixed Node.js expressions without executing submitted JavaScript.
./js-proof diff --suite bigint --seed 17 > observations.json

# Run formatting, linting, negative tests, proofs, clean replay, and comparisons in order.
./scripts/ci.sh
```

Finite comparisons help find modeling mistakes. The universal proofs do not depend on them. The design notes in Japanese cover the [semantics and trust boundary](docs/design/javascript-lean/semantics.md), [harness](docs/design/javascript-lean/harness.md), [metrics](docs/design/javascript-lean/kpi.md), and [CI gates](docs/design/javascript-lean/ci.md).
