# JSCert in Lean

This directory preserves the ES5 rules from [JSCert](https://github.com/jscert/jscert/tree/891828c11308350836cdb8e832e4d00ed3019d9c)
and defines a separate, repaired execution relation. For contracts on
JavaScript source files, start with [Flow](../examples/flow/README.md).
For a review of the translation and the open obligations, see
[verification status](STATUS.md), [rule review](risks.md) and
[the original Japanese notes](PORT-NOTES.md).

## Which statement do you need?

| Goal | Lean entry point | What the proof supplies |
|---|---|---|
| Build a finite execution from smaller proofs | [JComposition](JComposition.lean) and [JSequence](JSequence.lean) | An execution derivation for the chosen end state and completion once every required judgment is supplied |
| Prove an outcome is forced | [JPreservationForUse](JPreservationForUse.lean) | A loop example with existence and an iff for every candidate conclusion, in both modes |
| Inspect every helper used by a derivation | [JSitePlainTree](JSitePlainTree.lean) | A traversal proof conditional on the input and parse table, including the local domain evidence |
| Relate a repaired derivation to the imported rules | [JExecutionErase](JExecutionErase.lean) and [JRestore](JRestore.lean) | Forward and reverse transports with explicit premises for rule changes and representation choices |
| Compare two functions or infer a contract | [Writable parameter proof](source-mutable.md) | Complete return equivalence and Flow module results for sequences of Boolean writes and reset loops |
| Compare a source file with its registered Test262 judgment | [JModelFiles](JModelFiles.lean) and [model registry](models.csv) | Profile-specific agreements on the stated inputs, observations and final state |

For example, import `JSequence` and open `JsProof.JSCert.Typed.Execution`.
An `Open cfg need goal` proof can call a judgment from `need`.
`Open.plug` replaces each use with a proof with its own interface.
`Open.discharge` requires actual derivations for every remaining hole.
The result, `Derives cfg goal`, witnesses one finite execution. See
`nestedCleanup` for an exception preserved by a normally completing
outer finalizer. Proving termination on a domain or uniqueness across all
executions requires additional reasoning.

## 21. Imported rules

[The source ledger](audit-rules.csv) identifies all 938 constructors of the
five judgments and records the order of the 1,635 premises. The raw relation
is in [JRules](JRules.lean). [The Coq signature ledger](coq/binders.csv)
compares the binders of the original and repaired typed constructors with
the historical declarations. Structural matches alone do not prove that
an implementation of an auxiliary operation computes the Coq result.

## 22. Concrete operations

[The dispatch table](operations.csv) distinguishes 1,020 symbol and arity
pairs. The typed API has 1,024 rows after expanding overloaded uses.
[The operation proofs](totality.csv) classify each domain. Parsing through
a table is explicit. A missing entry supplies no evidence of a parse.
A JavaScript abrupt completion, an internal fault and a missing derivation
are three different observations.

## 23. Typed execution

[JTyped](JTyped.lean) retains the imported reference. [JExecution](JExecution.lean)
uses [reviewed changes](repairs.csv). In the example `for (;;) break;`,
the reference permits both a consumed break and an escaping break.
[The repaired loop theorem](JPreservationForUse.lean) excludes the
escaping result. Another example is the [signed string-index boundary](source-blocked.md),
where a missing result remains a missing result even when the modern
Test262 model returns a value. These distinctions are visible to clients.

## 24. Safety and composition

[JChecked](JChecked.lean) exposes 1,019 functions. Of these, 124 require
conditions in addition to typed, internally clean arguments.
[The occurrence ledger](sites-execution.csv) distinguishes a local proof,
a conditional one and a candidate with outstanding assumptions.
`NoSymbols.javascript_iff` instead quantifies over complete execution
derivations. It requires a well-formed program and well-formed successful
parser results. `NoSymbols.every` checks all nodes a derivation can visit
under the stated readiness and table conditions. A failed speculative
candidate need never occur in a complete derivation.

## Reproduction and trust

Use the [Lean replay](../.github/workflows/jscert.yml),
[historical Coq checks](../.github/workflows/coq.yml) and
[JavaScript proof workflow](../.github/workflows/proof.yml) on GitHub Actions.
[STATUS.md](STATUS.md) records revisions, commands, outcomes, and the
remaining assumptions. Python generates and cross-checks ledgers in the
port. Lean checks the proof terms. Coq checks the historical source
projections in separate jobs. The source archive's prebuilt logs and
compiled modules are excluded.

The port retains [JSCert's license](LICENSE-JSCert). The Japanese
[chapters 21–24](PORT-NOTES.md) document the original import before the
repairs and checks described here.
