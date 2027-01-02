# JSCert model integration

[![Local proofs by revision for registrations and distinct judgments](models.svg)](models.csv)

A script can be accepted by a specialized Test262 model before there is a way to use its result inside a larger proof. The current work connects each model to a shared description of the execution. The [port status](../../jscert/STATUS.md) describes which pieces can already be composed.

## Reading the lines

| Line | Unit | What counts |
| --- | --- | --- |
| Solid green | One of 2,229 registered profiles | A local Lean theorem connects the profile to a common judgment under explicit premises. |
| Dashed blue | One of 1,710 distinct source judgments | At least one registration using that judgment has such a theorem. |

For example, the [class model](../../jscert/JModelClass.lean) retains the final store and private memory after a successful execution. Its premise fixes the initial store. Using that proof after another piece of code requires a compatible state. A local theorem by itself leaves that step open.

Multiple registrations can share a source judgment. A theorem for one registration does not discharge the remaining registrations. The two lines overlap. Neither is a count of [Test262 files](../test262/coverage.md) or a percentage of the ECMAScript language.

## Inspect a point

1. Find the revision in the [full history](models.csv). The horizontal axis follows the first-parent history of [the registry](../../jscert/models.csv) from its [first version](https://github.com/kazhiramatsu/javascript-lean/commit/516ee9a9c45aebe78480a8e0eec360e8ab769f74). Each revision has equal space, including edits that changed a premise without changing either count. Dates use Japan Standard Time.
2. Inspect `jscert/models.csv` at that commit. Rows with `scope=local` identify the original `judgment`, the `common_judgment`, the `observation` preserved by the theorem, its `premises` and the work `remaining`. Rows with `scope=inventory` are still awaiting a theorem.
3. Look up the theorem in the [Lean audit](../../jscert/JModelAudit.lean). The [JSCert workflow](../../.github/workflows/jscert.yml) compiles the proofs and checks their dependencies. The chart records the inventory at each commit independently of CI status.

## Updating the graph

Use Python 3 and a full Git checkout from the repository root. After committing the new model ledger and audit, record through that commit and include both generated files in the next commit.

```sh
python3 -B scripts/model-progress.py --record HEAD
```

The [generator](../../scripts/model-progress.py) compares the ordered registrations and source judgments at every point. A different inventory needs its own series. Each CSV row contains the commit, time, SHA-256 of that ledger, inventory size, local count, number of source judgments and number covered.

`--write` redraws the graph from the saved CSV. With no arguments, the script checks the chart, the current ledger and theorem names without reading Git history. This allows a shallow CI checkout to catch stale output. After an independent Test262 milestone, use `node scripts/readme.mjs --write` to refresh the file counts from [the published summary](../test262/summary.json).
