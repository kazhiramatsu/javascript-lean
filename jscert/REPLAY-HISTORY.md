# Earlier JSCert replay results

This is a historical snapshot. For current counts and limitations see
[the live status](STATUS.md).

## Independent replay

[Run 53093995269](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53093995269)
checked the original port in commit `5bc095362bb818d20eb9ec8178fda5a699faf9ed`.
Exit code 0. This run used fresh checkouts of

* javascript-lean `b6190ca89fc64a0b6438decc74430b5400bb9298`
* jscert/jscert `891828c11308350836cdb8e832e4d00ed3019d9c`

The runner used Lean 4.37.1 (6be762c4573d467cf3159beda61a8e74cc269a36),
Python 3.12.3 with assertions enabled and Bash 5.2.21.
It ran `bash jscert/replay.sh "$PWD/snapshots/js" "$PWD/snapshots/coq"`.
The replay directory was
`/home/runner/work/javascript-lean/javascript-lean/jscert/run.hgZnpd`.
The workflow artifact contains `evidence/{inputs.log,replay.log,exit-code}`,
`jscert/run.hgZnpd/dependencies.log`, individual module logs, audit logs and
CSV outputs. The original distribution's logs are excluded.

| Check | Observed in the baseline |
|---|---:|
| Typed introductions | 938 / 938 |
| Operation rows | 1,024 / 1,024 |
| Checked functions | 1,019 / 1,019 |
| Totality and checked-API audits | 1,030 and 1,025 |
| Rejected terms in the two APIs | 10 and 2 |

## Source review and execution changes

[Run 53097311846](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53097311846)
replayed `13b0ad4afffcc83c73e7c82ab13d88a9ccdd1f58` against the same
inputs with the command above. Exit code 0 in `jscert/run.le82u8`. The
workflow artifact includes `JExecutionAudit.log`, `JOpenAudit.log` and
`JRepairAudit.log`, with 941, 941 and 121 checked declarations. All five
negative composition checks passed. This also rechecked the earlier cases
`invalidAccessor` and `unrestricted_false`.

* `audit-rules.csv` joins all 938 source declarations to raw and typed Lean
  constructors and the corresponding introductions. Three raw discrepancies
  occur at JsPrettyRules.v lines 2170, 3525 and 5250. See the source notes
  in those rows. Lines 2751, 3520 and 4664 need additional binder or
  answer-type review. No cross-prover equivalence is claimed.
* `risks.md` and `repairs.csv` identify 23 execution repairs. The pinned
  relation remains accessible. The structural review does not certify that
  every remaining rule is reachable, deterministic or correct.
* `calls.csv` has 6,525 original occurrences, including 501 involving an
  operation with an extra domain condition. `execution-calls.csv` covers
  6,519 occurrences and 498 such uses in the repaired relation. Five uses
  share the proof `Total.strict_accessor_site`. `parse_3` is elaborated
  through the configured parser instead of a direct function call.
* `JComposition.lean` covers all five judgments. `Open.plug` substitutes
  derivations with an exact interface. `closed_machine_iff` relates a
  finite sequence of proof obligations to an execution derivation.
  `JSequence.lean` composes blocks, program statements and finalizers.

## Call-site proofs and initial heap

[Run 53098476080](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53098476080)
checked `404712b3c800cc766ce8278dffacc2e691673212` in `jscert/run.eSl8wP`
with the pinned trees and toolchain above. It exited with code 0, including
198 additional public theorems, 1,907 local, 2,517 conditional and 2,096
open call sites alongside the five strict-accessor sites. The extended
inventory below adds representation and preservation obligations.
The source ledgers count
occurrences. Identical proof statements can serve more than one occurrence.

| Original relation | Occurrences | Evidence |
|---|---:|---|
| Strict accessor, using the preceding binding | 5 | `calls.csv` |
| No hypotheses | 1,733 | `sites-local.csv` |
| Previous guards | 220 | `sites-local.csv` |
| Conditional on clean inputs | 2,462 | `sites-conditional.csv` |
| Conditional on earlier child judgments | 252 | `sites-conditional.csv` |
| Conditional on representation invariants | 355 | `sites-representation.csv` |
| Conditional on entry invariants | 4 | `sites-entry.csv` |
| Open | 1,494 | `sites-open.csv` |

The 197 positive Boolean premises (`sites-accepted.csv`) and four
negated premises (`sites-negative.csv`) provide further observations
about overlapping sites. They are separate from the partition above.
The 933 constructor patterns in `sites-patterns.csv` are an independent
inversion view of the same sites. They are not additive. The local proof
counts concern `JTyped`. Changed sites in `JExecution` have their own
inventory. The initial heap proofs check all 74 identities, data property
references, internal slots, prototype paths, the global environment and
fresh allocation. See `Heap.initial_invariant` and
`Heap.strict_accessor_live`.

## Erasure and preservation

`erase-rules.csv` records the typed-to-raw obligations for all constructors.
866 reuse the literal raw rule and 72 require a supplement. The forward
proofs record binder constraints, coercions and child evidence explicitly.
The reverse inventory in `restore-rules.csv` uses the same partition.
`Restore.reverseChecked` needs a domain closed under local restoration and
entry evidence. `Restore.exactChecked` also uses the typed goal. Merely
checking the raw term cannot supply these hypotheses. For example,
`Restore` includes negative controls for missing indices and a code unit
of 65536. Equivalence with the Coq development is open.
The heap-aware preservation proofs use a
projection of the judgments onto selected command tags. Each projected
case has a proof for the original and the repaired execution relation.

[Run 53099966960](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53099966960)
reported an error at `JErase11.lean:149` in `jscert/run.KmtYQS`. The same
cast appeared implicitly and explicitly inside one rule. Simplifying the
former had also simplified the latter, leaving the original side unmatched.
The generator now transports both sides with the existing payload evidence
in seven affected rules. The 866/72 partition and premises have not changed.
The extension builder follows imports and finishes independent branches
when one fails. Replay fails on any missing or unsuccessful module.

[Run 53101884997](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53101884997)
checked the cast fix on `c902709fce8740641be5b6a885c672b7d5ace4c9`
and failed on two independent pages, `JExecutionEraseD.lean:71` and
`JExecutionEraseG.lean:45` in `jscert/run.5ttCo1`. A raw proof step had
overwritten the typed arguments used in two generated negative-zero
proofs. The generator now keeps both argument lists separate and checks
for this substitution.

The projection in `erase-execution.csv` handles all 938 rows. Two numeric
branches can reach an actual negative-zero discrepancy. The theorem
`Erasure.Repaired.referenceOrZero` retains that alternative. The
preservation theorems in `Invariant.Window.Segment` concern the explicit
command subset in `JPreservationSegment.lean`.

## Composing programs

[Run 53100249924](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53100249924)
checked `eb29277204446b50bad4e01b3d7fa05d369d77da` with the driver
workflow. It passed 38 Rust tests including the three Lean regression
modules, 116 Flow model audit entries and 24 Node observations. A fresh
`flow check` of `examples/flow/quotient.mjs` spent 31,592 ms building the
model, 487 ms checking the input and 970 ms checking its proof in that run.

The JSCert replay now reuses frozen dependencies only when their source
hashes match the current Flow imports. `flow-dependencies.log` records
every reused and additional module. `JFlowOrdinary.lean` connects data
reads (including inherited reads) to JSCert's ordinary fragment and the
Test262 object rules. A write followed by a read preserves the other
locations and keys. For a getter the JSCert call derivation is a separate
premise. `JFlowFinally.lean` proves both directions for completed cleanup
runs and Test262 control flow. `JFlowSource.lean` compares a source-bound
throwing finalizer with the corrected typed rules.

[Run 53102470646](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53102470646)
checked `4497bc07a5157aa45d5ecd66044d4c92faf7758f`. All 39 Rust tests
passed. The driver checked 155 model declarations, five source-bound
proofs and 95 Node observations. The five modules shared one model build
of 40,683 ms. Total batch time was 46,927 ms. The independent quotient
check took 41,884 ms including 40,084 ms building the model.

[Run 53103719195](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53103719195)
caught a stale `operations.csv` at line 144 for
`516ee9a9c45aebe78480a8e0eec360e8ab769f74` in `jscert/run.VuUkKR`.
The caller guard had moved the source locations. The table was regenerated
with `tables.py`. The updated execution relation restricts two additional
string-index rules to represented, nonnegative indices and exact lengths.

[Run 53104473212](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53104473212)
checked `78938d63baa2bb47d5ca10b39e86854662ef0985` in 433 seconds.
The previous driver run took 764 seconds. Both timings include setup.
The four parallel groups scheduled all 39 Rust tests exactly once, with
one thread per test process and per Lean invocation. The group timings
printed zero in this run due to a Bash variable shadowing `SECONDS`.
The independent workflow times and the driver's own batch timings were
unaffected. There were 169 audited Flow declarations, 146 Node observations
and five complete module proofs. The `fromUnknown` contract covers every
argument list and receiver, including calls without an argument.

[Run 53105455144](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53105455144)
checked the driver in `d86059e77af04a0a8abdbe1c78dff0a0e352e07c`.
The group timings were 271, 302, 303 and 362 seconds. It verified 190
model declarations, six module proofs and 218 Node observations. All
39 Rust tests passed once. The batch took 52,677 ms with a 45,893 ms
shared build. These figures include an accessor update in
`examples/flow/Bump.lean`. The separate JSCert replay includes the
signed-index counterexample in `JRestoreStringTests.lean`. `Own.keepPath` proves stability of an arbitrary
lookup path across a data write to a different key.

## Model registry

The replay checks the pinned Test262 harness and Rust profile list. The
`models.csv` ledger has 2,229 registrations, linked to 1,710 distinct
primary judgments in `model-judgments.csv`. These counts measure harness
entries and reused judgments, independent of the number of passing files.
The 19 parse rejections prove an isolated violation, an unchanged state
and absence of requests before any continuation. The assertion and class
profiles expose local executions. The latter retains the class store and
supports a subsequent property observation. These 21 projections do not
extend to all modules. The other 2,208 registrations are inventory only.
`JModelPipeline.lean` binds parser evidence for an exact source to an
arbitrary continuation. A parse failure without a violation witness
blocks verification.

The next obligations are remaining call-site domains, preservation,
runtime progress, semantic correspondence and profile coverage. The
`sites-open.csv` rows and the rule review contain identifiers for follow-up.
