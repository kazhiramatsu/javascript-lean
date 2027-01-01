# Checking the same Test262 observations in both calculi

## Source and observations

`JSourceReplay.lean` imports the reviewed StringExotic lexer, parser,
evaluator and semantic predicates. Its `StringReplay.pass_cut` uses the
same `bind`, `comment`, `lex`, `parse`, `uses` and `evaluated` evidence
as the original source-bound certificate. One extra compile-time check
closes `StringReplay.gate program = true`. The original certificate follows
from the new one by `StringReplay.original`.

`StringReplay.complete_iff` characterizes `Ran` by the original
`StringExotic.Verified` and the extra domain check. The sequence is
nonempty. `StringReplay.at_index` gives one allocated location and one
post-state for every assertion in the sequence. For every position the
proof retains all of the following.

* `ByteIndex.Checked` includes the resolved operand and primitive receiver
  or wrapper, the Test262 Get or immutable descriptor probe, and the
  operand-specific condition for a power expression.
* `StringReplay.Line` gives the exact name, observed value and own
  descriptor. `Line.unique` rules out two such observations with different
  values, keys or descriptors. It does not assert global determinism for
  the underlying historical semantics.
* `Line.post` gives concrete typed and execution derivations of
  `spec_object_get_own_prop` at the same post-state. Indexed code units
  use the signed conversion proof and, for widened bytes, the projection
  in [source-string.md](source-string.md). Missing ordinary keys use
  the actual `ToInt32`, absolute value and spelling test. Consequently
  `"-1"` and `"4294967295"` differ from the spelling of their converted
  magnitude. Numeric -0 resolves to the canonical key `"0"`.

The ordinary write remains a successful Test262 Set. `Frame.changed`
constructs both complete DefineOwnProperty derivations from the prior
missing descriptor and the default define method on an extensible box.
It also identifies the unique post-state of the storage operation.
`HeapReplay.Ready.set_iff`, `remove_iff` and `property_iff` apply to
arbitrary typed, clean, present ordinary records. The updated object is
formed by `Has.objectUpdate` or `Has.objectRemove`, then installed by
`F.object_write_3`. These operations alone do not check JS-level
permission. The original profile supplies the assignment's separate
permission and receiver proof.

## Limits

The comparison relates own observations. The Test262 heap also has a
length and a prototype chain. Its inherited reads remain part of the
original Get proof. The other heap uses a fresh, null-prototype box. It
is not a whole-heap simulation or a proof of equivalence to Coq.
`"length"` is outside this comparison. Canonical keys must pass the
actual signed conversion and formatting checks. In particular the old
conversion at `2147483648` cannot pass. A modern profile can succeed
without a companion proof. For an arbitrary source the evaluator and
the companion gate are both required. A false assertion fails the first
regardless of the gate.

The fast paths in `JSourceReplayKey` and `JSourceReplayGuard` are
proved against the actual conversions. They avoid kernel reduction of
well-founded library string operations on the selected names. Other keys
use exactly the same functions. A kernel proof for a new spelling may need
another conversion lemma even if the executable gate computes true.
`JSourceReplayTests` contains independent examples including a supplementary
UTF-16 fragment, an unrelated observation after a write, a fresh numeric
shadow, wrong power metadata, an incorrect expected value and a signed
boundary.

## Pinned input replay

Run `python3 source_replay.py --check` to compare theorem inventories.
The build order from `python3 source_replay.py modules` follows
`JSourceStringProfile` and `JHeapKeys`. The companion replay also needs
the pinned `Test262Reflexivity` tactic and the registered completion bridge.

After the Lean modules have been built, the Actions job runs
`python3 source_cases.py "$repo" "$JSCERT_TEST262"` in the disposable
build directory with its absolute `LEAN_PATH`. The reviewed inputs are
the JS model checkout at `b6190ca89fc64a0b6438decc74430b5400bb9298` and
Test262 at `3bdf15a6e251c469fea90cc613486b84272785a7`.

The mutable `for`, countdown `while` and `try` loop proofs use one
Lean process per mode. The previous combined `for` replay exceeded 1,300 MiB in the
kernel when checking the second mode. Each process now checks the full
original theorem and its own mode's ordered history. It derives coverage
from the checked verdict vector with `List.all_map`, so decoding is
only reduced once. The limit is 2,048 MiB for an isolated history and
1,300 MiB for other files. Each mode records the digest of the Lean
source it checked. Missing or repeated modes fail the replay.

The harness checks the target registration, the unmodified case template
hash in `models.csv`, the snapshot elaborator file, harness dependency
hashes, and the SHA-256 of each source in `source-cases.csv`. It extracts
the single needed elaborator from its pinned source and keeps the
original Case0 including all original proof obligations. Only the fixed
companion theorem and expected label checks are added. Source text is
kept in temporary data files and the original UTF-8 echo must agree
exactly. Success requires all expected kernel checks with the exact
theorem names and only the permitted Lean axioms. Neither missing verdicts
nor an empty source sequence are successes.

`source-cases-results.csv` records one row per source and mode. The
`modern` vector tracks the existing Test262 assertions. A result row
requires the whole modern proof, so every entry in this column is `T`.
The `legacy` vector records agreement (`T`) or a proved difference (`F`)
between the observed values in that proof and the companion ES5 model.
The two columns follow source order. The separate totals count assertions
in each mode. They do not count files.

The [String comparison](source-write.md) adds an optional setup bit and
a read vector in source order. For these inputs the existing gate
implies that all reads and any attempted write agree on the same
post-state. Only the original assertions contribute to the totals.
Each [reference comparison](source-ref.md) also checks the parsed
optional write. It is the key `foo` with numeric value 1 in
`15.5.5.5.2-1-1.js` and absent from the other fourteen files. The
proof for the write starts with the bound property reference and
the evaluated right operand, and determines the result of the
assignment as well as the subsequent property read.

The [expression comparison](source-access.md) uses the parsed
write to reconstruct a second expression with the same receiver
bound as `this`. The `bound_receiver` theorem in the single write
case checks the assignment, the result and the next read against
the parsed assertion. This separate control does not derive the
Script's declaration or resolution of `s`. Neither the reconstructed
expression nor its read contributes any file, mode or assertion
to the comparison totals.

CompletionFlow uses the same parsed assertion list in both models.
The `Counted` and `WithScopes` bridges check their domain and the
complete `List (Option Bool)` by kernel reduction. Three additional
`for` files use `Mutable` in strict mode, with a fresh declarative
environment, and `Persistent` in non-strict mode, retaining global
writes between evaluations. Both modes require their own domain
and result-vector proofs. The non-strict receipt also proves the
final global correspondence and preservation of the environment and
allocation cursor.

The `Countdown` bridge covers `while/cptn-iter.js`. In each mode
it checks both assertions and links the evaluations by a single
execution history from the initial state. The empty loop body
preserves the preceding completion in the historical model. The
modern assertion expects `undefined`. The second body produces 3
in both models.

The `Tried` bridge compares six loops that use `break` or `continue`
in a `try` with a catch, a finally, or both. In each mode it tracks the
loop counter through the direct eval and the allocations for local
declarations and catch parameters. The historical evaluation returns
the preceding non-undefined value. The modern assertion gets `undefined`.
The modern driver handles assignment of the outer result separately
from the counter used by the inner eval.

A legacy `F` requires `some false` on a covered comparison and the
corresponding indexed semantics. The modern assertion must still pass.
The manifest requests 15 StringExotic and 51 CompletionFlow files in
two modes, plus two `completionFlowSloppy` files with the `noStrict`
flag. Those two rows must have empty strict fields. The three
formerly strict-only comparisons now require both modes in
`source-cases-results.csv`. The previous
`source-cases-partial-results.csv` remains as a header-only output.

The expected totals for 68 files and 134 modes are 400 modern successes,
199 historical agreements and 201 historical differences. Only a
successful Actions replay of the pinned sources confirms these totals.
This job uses no native JS engine and adds no new JS conformance count.

If a CompletionFlow certificate fails, a separate diagnostic run evaluates
the comparison vectors for each registered mode on the same parsed input. The
diagnostic only reports the expected and computed lists. A failure of
the original Lean command is final, irrespective of the diagnostic.
