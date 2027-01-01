# JSCert port verification status

This snapshot describes `fd1eae5034e7ec327152b2a56fb6bf6c300fb2c8`.
Evidence is tied to the revisions in the run table. The latest extensions
are awaiting the combined replay. [Earlier results and failure
diagnoses](REPLAY-HISTORY.md) include the initial bundle and the first
repaired rules.

## What has been checked?

| Stage | Scope and evidence | Remaining work |
|---|---|---|
| 0. Reproduction | The original replay passed from fresh pinned sources. The [Lean job](../.github/workflows/jscert.yml) regenerates and byte-compares sources, proof inventories and CSV files. | Replay every change on GitHub. Keep the separately pinned dependency tree. |
| 1. Rule review | [938 constructors](audit-rules.csv) in five judgments, 1,635 ordered premises including 1,020 child judgments and 615 guards. [27 changed rows](repairs.csv) in `Execution`. | Explain or discharge remaining representation and operation assumptions. The repaired relation deliberately differs from the imported one. |
| 2. Call domains | [6,525 uses](calls.csv) in the reference and [6,519](sites-execution.csv) in execution. Every rule participates in [input propagation](sites-plain.csv). | A candidate-level proof is still conditional or unavailable in some cases. The derivation-level result below needs clean, symbol-free inputs and a parser condition. |
| 3. Semantics | [Open composition](JComposition.lean) and finite proof search cover all five judgments. [Loop repair](JPreservationForUse.lean) proves existence and exclusivity for the example. | General heap preservation, progress and determinism of the entire repaired ES5 relation are open. Unsupported syntax can lack any derivation. |
| 4. Correspondence | Lean erasure and restoration cover all 938 constructor shapes under the stated transports. [Coq](coq) checks 943 explicit source declarations, [6,415 binder comparisons](coq/binders.csv) and [87 dependency reports](coq/probe-dependencies.tsv). | Cross-prover correspondence is partial. A matched signature does not equate two evaluators. Source lemmas can depend on historical assumptions. |
| 5. Model integration | [2,229 registrations](models.csv), [1,710 distinct primary judgments](model-judgments.csv), 2,111 templates. 46 local projections, 2,183 inventory entries. | Use each row's `required_stage` and `remaining` fields. A projected profile still needs a state and continuation compatible with its consumer. |
| 6. Delivery | Public sources, generator checks, negative controls and [workflow artifacts](https://github.com/kazhiramatsu/javascript-lean/actions) document reproducibility. | Full integration and its final clean replay are pending. |

## Execution and safety

There are two independent counts of 1,020. The symbol and arity pairs in
[operations.csv](operations.csv) identify auxiliary operations. Child
judgments are premises in the rule table. Expansion gives 1,024 typed rows
and 1,019 helper functions, including 124 with additional domain
conditions. [The domain ledger](totality.csv) describes those conditions.

For the repaired relation [sites-execution.csv](sites-execution.csv)
records 2,413 proved, 2,991 conditional and 1,115 open occurrences.
[sites-arguments.csv](sites-arguments.csv) identifies the last group by
constructor, premise and argument path. It includes 878 input inversions,
213 fresh variables and 24 quantified candidates. The separate
[sites-open.csv](sites-open.csv) concerns the original rule set.
Candidate checks ask what can be established **before** a guard succeeds.
Counterexamples prevent simply assuming every attempted candidate is safe.

[NoSymbols.execution_iff](JSitePlainTree.lean) runs in both directions
between a completed execution and the inspected relation under
`Tables cfg` and `Ready g`. It propagates the root condition using the
actual guards and earlier child derivations. The proof covers all 3,060
child input positions. `every`, `noFault` and `noForeign` concern all
possible derivations rooted at such an input. `default_iff` uses
`Invariant.InputOK` with empty external tables. `javascript_iff` requires
`Invariant.Source` on the program and each successful parser result.
Open derivations need contracts for their holes. These are conditional
safety statements. They do not manufacture terminating executions.

[The original loop](JPreservationForUse.lean) admits two conclusions for
`for (;;) break;`. In both strict and non-strict mode the repaired rules
allow exactly the consumed result in this example. The repair also
restricts propagation from intermediate try and loop forms. Further
proofs include declaration, lookup and update of local cells, shadowing,
and exclusion of stale results in [the local lemmas](JPreservationLocalLaws.lean).

## Correspondence and counterexamples

* [Erasure](erase-rules.csv) splits into 866 direct and 72 supplemental
  cases. [Repaired execution](erase-execution.csv) has its own table.
  `Erasure.Repaired.referenceOrZero` preserves the alternative of a path to
  a signed-zero discrepancy. [Restoration](JRestore.lean) requires an
  invariant closed under the selected rule evidence.
* The [binder table](coq/binders.csv) marks 6,386 execution matches by
  shape, five environment identifiers represented by naturals, three
  [length conditions](JSourceLengths.lean) and seven binders removed by
  repairs. The other 14 rows include nine define-properties adjustments,
  one shadowed output, two coercions and two narrower roles.
* The historical jobs compile Coq 8.4 with the pinned proof sources and
  Coq 8.5 with a [reviewable compatibility patch](coq/compat.patch) and
  checked postimages. The 8.5 job runs `coqchk`. Of 87 selected
  [dependency queries](coq/probe-dependencies.tsv), 32 are closed and
  55 report assumptions. The imported library contains admitted and
  [invalid statements](source-string.md#two-invalid-assumptions-in-the-pinned-tlc).
  Dependency checks exclude the known false claims from these queries.
  The loaded library is not assumption-free.
* [String conversion](source-coercion.md), [indexing](source-index.md),
  [own descriptors](source-own.md) and [ordinary reads](source-get.md)
  are separate comparisons. The [source replay](source-replay.md)
  preserves profile inputs and distinguishes the wrapped sign-bit key
  `"2147483648"` from an ordinary miss. The [blocked case](source-blocked.md)
  can have no execution where a current ECMAScript lookup would return
  `undefined`. [Typed array copies](source-copy.md) check actual writes
  from string data. [UniqueGet.Exact](source-get-only.md) rules out
  different answers in the repaired relation. It retains existence alone
  for the original typed relation. A case manifest by itself certifies no
  execution.

## JavaScript programs and Test262

[Flow](../examples/flow/README.md) checks the included source, file-level
contract coverage and all finite outcomes plus termination under each
precondition. [The returned counter](../examples/flow/Counter.lean)
quantifies over a BigInt and every finite sequence of calls. A caller has
to prove the first precondition. The scope of the parser, heap and
intrinsics is documented alongside those examples.

[JFlowOrdinary](JFlowOrdinary.lean) connects ordinary reads and writes to
the Test262 object rules and the ordinary fragment of JSCert. A getter
needs its own call derivation. [JFlowFinally](JFlowFinally.lean) compares
the two directions of completed cleanup and [JFlowSource](JFlowSource.lean)
connects one source-bound throwing finalizer. [JModelNumbers](JModelNumbers.lean)
checks arithmetic against the pinned model. None of these transfers
arbitrary property hooks to every profile.

The 46 registry projections include 19 isolated parse violations and 27
execution or linking projections. The [Test262 proof selector](../test262/flow-proofs.mjs)
requires the original theorem and an additional composition theorem for
selected profiles. Both use the same case and source echo. The additional
theorem contributes **zero** extra files to the Test262 coverage numerator.
A single proof of profile agreement does not establish equivalence of
the full source grammars or all heap representations.

## Recorded GitHub Actions results

| Run | Revision | Result |
|---|---|---|
| [Original replay](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53093995269) | `5bc09536` | Exit 0, all 938 introductions and both checked APIs |
| [Repaired replay](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53115428808) | `af8ccd84` | Exit 0 on this earlier revision |
| [Full Test262](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53114646586) | `c5fb58cc` | Exit 0, 50,750 of 54,112 files and 97,707 modes |
| [Driver](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53126261627) | `180a602d` | Exit 0, 40 Rust tests, 447 model audit entries, 11 file or graph proofs, 534 Node observations |
| [Port replay](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53126247362) | `180a602d` | Failed after compilation. Two forbidden words in comments triggered the source audit. The comments were fixed and the same check now runs before dependency compilation as well. |
| [Historical Coq](https://github.com/kazhiramatsu/javascript-lean/actions/runs/53126589161) | `f26563c1` | Exit 0 for both versions including the selected dependency checks |

The driver recorded 99,252 ms for a cold standalone check and 115,396 ms
for the whole batch in the cited run. See the individual run for setup,
worker and model-build times. Node observations are differential tests.

## Reproduction

The CI environments pin javascript-lean
`b6190ca89fc64a0b6438decc74430b5400bb9298`, JSCert
`891828c11308350836cdb8e832e4d00ed3019d9c`, TLC
`1c0728037476db697b3b6a9480af4223b0f52077` and Test262
`3bdf15a6e251c469fea90cc613486b84272785a7`. The Lean toolchain is 4.37.1.
The jobs use fresh directories and invoke Lean with `-j1`. The equivalent
commands below assume the workflow checkout paths and separate Coq jobs.

```sh
JSCERT_TEST262="$PWD/snapshots/test262" bash jscert/replay.sh "$PWD/snapshots/js" "$PWD/snapshots/coq"
COQ_RELEASE=84 bash jscert/coq/replay.sh upstream tlc "$RUNNER_TEMP/replay84"
COQ_RELEASE=85 bash jscert/coq/replay.sh upstream tlc "$RUNNER_TEMP/replay85"
```

The [workflow](../.github/workflows/jscert.yml) uploads input revisions,
exit status, dependency hashes, the isolated replay, per-unit logs and
audits. The Coq jobs retain constructor types, assumptions, dependency
reports and the compatibility inputs. The Lean checks restrict proof
dependencies and compare names and multiplicities. Negative controls
mutate guard order, delete rows and change declarations.

The next concrete obligations include lifting domain preservation to all
visited states, carrying the [read criterion](source-get-only.md)
through inherited properties and closing the gap at the signed index without hiding the older result.
For each added profile, preserve a caller-visible state and prove a
continuation theorem before increasing the integration count.
