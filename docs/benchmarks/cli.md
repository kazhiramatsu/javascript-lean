# Measuring JavaScript verification

[Headline results](../../README.md#performance) · [Individual timings and claims](cli.json) · [Corpus throughput](README.md)

The CLI benchmark asks how long it takes to check one file and recheck its evidence. The Flow measurement asks how much time a batch of reviewed proofs spends on its shared model. Both use hosted Ubuntu 24.04 runners, Rust 1.93.0 and Lean 4.37.1 with `-j1`. The jobs ran separately and used different driver builds.

## Verification and replay

[Run 53302675736](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53302675736/attempts/1) measured [revision 24d612a](https://github.com/kazhiramatsu/javascript-lean/commit/24d612afdb2bdb297ebc8c3d6b303e69a1ce640d). Each profile ran once, in the order below, on the same x86-64 runner. The [workflow](../../.github/workflows/proof.yml) built the release binary before starting the measurements.

| Module | Proved | Refuted | Verification and replay pairs | Failed pairs |
| --- | ---: | ---: | ---: | ---: |
| [guarded.mjs](../../examples/guarded.mjs) | 2 | 1 | 20 | 0 |
| [values.mjs](../../examples/values.mjs) | 5 | 2 | 20 | 0 |
| [stride.mjs](../../examples/stride.mjs) | 1 | 0 | 20 | 0 |

A refuted claim has a checked counterexample. It is a successful measurement if replay checks the same evidence. An undecided claim, inconsistent certificate or replay error fails the trial. The [benchmark driver](../../src/bench.rs) publishes percentiles only when every trial succeeds.

- **Model build** measures compilation and the theorem audit for the shared Lean imports in a fresh directory. This single measurement per profile excludes toolchain installation and Rust compilation.
- **Verification** reads the source and contract, checks their bytes against the initial snapshot, verifies all declarations and writes a new evidence bundle.
- **Replay** loads that bundle, compares the inputs on disk and rechecks the evidence in a separate Lean invocation. Every pair uses a new directory. Only common Lean modules are reused.
- **Percentiles** use nearest rank after a single warm-up pair. With 20 timed pairs, P50 and P95 are the 10th and 19th sorted samples for each operation. Times are in milliseconds in the JSON. These small samples provide a baseline for these files. Their P95 can vary with runner load.

To repeat this on GitHub Actions, dispatch [JavaScript semantics](https://github.com/kazhiramatsu/javascript-lean/actions/workflows/proof.yml) with `preview` set to `bench`. Select the revision you want to measure. The `js-proof-bench-…` artifact has one `js-lean.baseline/1` report per example. The reports appear in `baseline.reports` in [cli.json](cli.json).

```sh
export RUSTUP_TOOLCHAIN=1.93.0 LEAN_NUM_THREADS=1 RUST_TEST_THREADS=1
cargo build --release --locked --jobs 1
target/release/js-proof bench examples/guarded.mjs \
  --spec examples/guarded.spec.json --iterations 20 --json
target/release/js-proof values bench examples/values.mjs \
  --spec examples/values.spec.json --iterations 20 --json
target/release/js-proof descent bench examples/stride.mjs \
  --spec examples/stride.descent.json --iterations 20 --json
```

## Sharing a Flow model

[The Flow job](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53301706265/job/165069054857) at [revision e55e8da](https://github.com/kazhiramatsu/javascript-lean/commit/e55e8da78e6412556126e95053356c79c0b6b647) used the debug driver from [`./js-proof`](../../js-proof). Its [batch](https://github.com/kazhiramatsu/javascript-lean/blob/e55e8da78e6412556126e95053356c79c0b6b647/scripts/ci.sh#L89) contains 34 single-module proofs and one three-module proof. Only supply reviewed Lean code to [`flow batch`](../../examples/flow/README.md#check-a-batch). It runs with your permissions.

| Metric | Time |
| --- | ---: |
| End-to-end time reported by `flow batch` | 331.722 s |
| Shared model build and audit | 291.224 s |
| Time after subtracting the model build | 40.498 s |
| P50 per case after setup | 1.031 s |
| P95 per case after setup | 1.670 s |

All 35 proofs succeeded. The last two rows use the sum of `inputMs` and `proofMs` for each case, ranked across different proofs in a single batch. They describe the mix of cases, while the release benchmark above repeats the same inputs. Bookkeeping and rounding account for the small difference between elapsed time and summed case times. The timings in `flow.report` come from the job's `flow-batch.json`. Dispatch `preview=driver` to collect another batch.

## Corpus throughput

The [Test262 performance graph](README.md) records complete successful corpus runs. It tracks workers, modes per second, batch latency and peak memory. A mode is one concrete test configuration. The contract benchmarks measure a different task, proving or refuting a property over the specified input domain.
