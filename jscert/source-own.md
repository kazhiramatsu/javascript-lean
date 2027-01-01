# A bounded repair for string own properties

`JSourceOwn*.lean` lives beside the earlier [negative result](source-blocked.md).
It leaves the original Coq rules, their typed Lean rendering and the guarded
`Execution.Derives` judgment in place. The new judgment is
`JsProof.JSCert.Source.StringOwn.Derives`. It is a local replacement for
the string object's own-property method on string keys. It does not run an
arbitrary JavaScript program or certify a JavaScript engine.

## Which operations run

* A witness of `Layout` includes the typed heap, pointer, successful fetch,
  string method slot and matching valid UTF-16 payload of length at most
  4,294,967,295. Both the judgment and evaluator require this restriction.
  A valid UTF-16 key may contain unpaired surrogates. Keys supplied as
  symbols and coercion of arbitrary objects are outside this operation.
* `probe_iff` constrains **every** execution derivation of the ordinary child
  to the precise entry, including absence. The method dispatch uses the
  original `object_method` test. A table hit returns that reply unchanged.
  `table` and `after_put` establish an actual shared derivation even after
  a typed table update. A low-level update alone gives no permission to
  mutate a read-only property.
* On a miss, `casts` derives the original conversion judgments at their
  computed outputs. The edit chooses `spec_to_uint32` in place of the
  signed operation. It excludes the sentinel 4,294,967,295 and compares
  the entire reprinted key before reading a character. `index_iff` proves
  that untrusted candidates from signs, junk or overflow cannot fake a
  decimal index. `scanner` proves equality to the independently implemented
  pinned array-index recognizer. The result comes from the port's original
  comparison, substring, descriptor and return functions.
* `returns`, `run_iff` and `deterministic` give an evaluator, inversion and
  uniqueness. `iff` relates all results to `StringIndex.own` with the
  **same** ordinary table. `hit` and `indexed` connect character results to
  the pinned Test262 StringExotic heap search when the site is unwritten.

## Distinguishing the comparisons

On the allocated empty-table intermediate of the original string proof,
`agreement` is exact for every valid key. A common reply of the typed,
guarded and replacement judgments exists precisely if the key is not
`"2147483648"` and any character named by it has index below 2³¹.
This intermediate precedes installation of the ordinary `length` entry.

* `boundary` uses the same allocated state and key as `Forced.separation`.
  On `"ab"`, the typed reference can return `"a"`, the guarded relation
  has no derivation and the replacement derives descriptor absence. The
  pinned heap read returns `undefined`. The historical Coq byte-string
  projection at the selected negative index gives an empty string as
  recorded in the earlier certificate. That is a separate observation.
* `upper` covers each actually present index strictly above 2³¹ within
  the pinned range. The earlier judgments admit an absent descriptor.
  The pinned heap and the new judgment agree on the immutable code unit.
* `Ideal.hit` describes ideal decimal positions independently as
  `word = digits i` and `i < str.length`. `Ideal.agreement` exactly
  characterizes the ordinary-table-miss case for **any** text length:
  the pinned scanner agrees at a key unless it names a present character
  at or above 4,294,967,295. `Ideal.all_keys` proves that agreement at all
  valid keys holds exactly up to length 4,294,967,295. `Ideal.first`
  gives a symbolic minimal witness at length 4,294,967,296 and key
  `"4294967295"`. This length is within the ECMAScript ceiling 2⁵³−1.
  The witness concerns the unguarded pinned property function, outside
  the pinned `Created` domain. `reject_long` rules out applying the new
  judgment at this length. No actual allocation of that size is assumed.

The ideal characterization covers canonical decimal integer positions.
The proof does not formalize all ECMA-262 number conversions for larger
strings or infer equivalence of Coq and Lean.

## Audit

Build after `JSourceBlockedTests` and `JSourceReplayCarry` (including
`JSourceReplayWrite`). Use `python3 source_own.py modules` for the order
and `python3 source_own.py --check` to check the generated audit text.
`source_own.check(audit)` compares all 40 public theorem names against
the actual axiom reports. The audit has no dependency on executing Test262
sources locally.
