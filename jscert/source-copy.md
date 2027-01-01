# Strings passed to TypedArray.prototype.set

## What the transfer proves

`StringCopy.pass_iff` pairs the existing `TypedSetPrimitive.Pass`
with a `StringCopy.File` on the same effective source, for any port
configuration and typed execution context. The file carries the original
lexing, parse, and successful program predicate, plus an ordered list of
observations. The supplement imposes no extra string cutoff.

`Rows.position` identifies the entry for any call by the number of string
calls before it. The receipt at that position retains the selected target
family, the source, the observed list of UTF-16 code units, the opening
and final states, the resulting column and the input's assertion.
`Rows.identify` and `File.exact` force the whole observation list, with
duplicates and in order. An empty string contributes one empty entry.
A non-string contributes none and still requires its original validation.

The observation relation is independent of the source projection.
`Trace.next` requires an actual successful Get of a singleton string at
the current index and then a successful Put of that very value at the
offset-adjusted index. Each operation receives its predecessor's heap.
`read_iff` characterizes successful runs through this trace in both
directions. The reverse direction constructs the original machine run,
including receiver validation, offset conversion, boxing, the own
length read and the bounds check. The following results use this
relation.

* `Receipt.fresh` gives the target machine's exact wrapper ID, its
  persistence in the final heap, the final array image and one edit
  per unit. `Trace.change` strips later edits to locate an individual
  write in the final log.
* `Receipt.length` and `Receipt.unit` combine the pinned Get with the
  [common own descriptor](source-box.md) in the Lean reference,
  guarded execution and replacement relations. The same post-conversion
  wrapper on each side supplies every read. The index is less than 10
  because the parser checks the initial target size and the machine
  checks that the whole copy fits. These two checks imply the historical
  signed conversion condition for every accessed position.
* `put_iff` separates ToBigInt from numeric conversion and gives the
  exact edit under the attached-buffer condition. This condition is
  recovered from the receiver inspection and preserved through the run.
  `Receipt.bytes` applies the pinned storage proof to the very same
  log, for each supported mutable factory, element type, Float16 choice
  and byte order. `Receipt.image_exact` rules out a second observed array
  for the same call.
* `File.log` uses the original executable verifier. It obtains the same
  vectors by inspecting the saved boxes of the completed machine runs.
  The guarantee for these fuel-bounded runs requires a successful
  verifier. A run that returns no result supplies no certificate.

The shared historical observation ends at boxing and own property
descriptors. The transfer, scalar conversions, byte effects and expected
destination arrays are properties of the pinned TypedArray model.
The bridge neither identifies the two heaps nor supplies an ES5
TypedArray implementation. Its historical judgments are local Lean
derivations. There is no claim of equivalence to Coq.

## Reproduction and counts

The audit uses `python3 source_copy.py modules` after `JSourceBoxTests`
and the pinned `Test262Reflexivity`. The regenerated
`JSourceCopyAudit.lean` is checked by `python3 source_copy.py --check`
and `source_copy.check(audit)` against the 65 public theorem reports.
`JSourceCopyTests` covers both numeric and BigInt destinations, a stale
destination, exchanged units, a missing box, and an empty string.

For the original files the Actions stage calls
`python3 source_box_cases.py "$repo" "$JSCERT_TEST262"` after the proofs.
The script uses the pinned case template and snapshot via
`source_cases.py`, checks source and helper hashes and requires the
source echo. It checks `Case0.proved`, `family`, `tasks`, `sources`,
`saved`, `replay` and `exact_reads` before recording either mode.
The original proof binds every task. The two vector equalities cover
the parser projection and saved heap respectively. The replay theorem
and its uniqueness corollary cover the ordered Get and Put evidence.

The two inputs in `source-box-cases.csv` request five BigInt tasks and
four numeric tasks. Each has one string call. Expected across both modes
are 18 original tasks, four string boxes, four shared length reads and
12 shared unit reads. `source-box-cases-results.csv` reports vectors
and counts separately from `source-cases-results.csv`. A unit read is
counted once per source position and mode, regardless of how many
element types, factories or byte orders the storage theorem covers.
Only a successful pinned replay confirms the requested counts.
No extra JS engine run or Test262 conformance count is implied.
