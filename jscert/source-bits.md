# Binary64 at the JSCert boundary

The original source tests equality with one constant `JsNumber.nan`.
Flocq 2.5.2 retains the sign and payload in its `binary64` representation.
The Lean JavaScript model [NumberValue](../lean/NumberValue.lean) identifies
all NaNs and preserves the signs of both zeros.

## Evidence

* [JSourceBits.v](JSourceBits.v) applies the range theorem and both round
  trips in `Flocq.Appli.Fappli_IEEE_bits` to the actual
  [JsNumber.number](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsNumber.v#L9-L21).
  The module imports the pinned `JsPreliminary` declarations. It expresses
  [ToBoolean](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPreliminary.v#L56-L59),
  [strict equality](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPreliminary.v#L136-L162)
  and [SameValue](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCommon.v#L110-L128)
  as integer word predicates. The source has a comment identifying multiple
  NaN representations as an open issue. Only a successful Coq build checks
  the proof terms. Consult the ten `Print Assumptions` reports for their
  dependencies. In particular the original number comparability instance
  is admitted in JSCert. The Coq library recheck has a separate status.
* [JSourceBitsWords.lean](JSourceBitsWords.lean) treats the same integer
  range, 0 through 2^64 − 1, and evaluates the projected declarations with
  word equality. [source_bits.py](source_bits.py) checks the ten statement
  pairs, including binders, word bounds, side conditions, Boolean
  connectives and witness payloads. It checks the public theorem inventory
  against [JSourceBitsAudit.lean](JSourceBitsAudit.lean). Comparing statement
  surfaces cannot certify either proof term or the translation between the
  proof assistants. See [the projection boundary](source-projection.md).
* [JSourceBits.lean](JSourceBits.lean) proves exact criteria for disagreement
  on arbitrary words. [JSourceBitsRules.lean](JSourceBitsRules.lean) connects
  those predicates to the typed truth and strict comparison operators and
  the concrete value equality test. [JSourceBitsControls.lean](JSourceBitsControls.lean)
  uses the same two low-bit-distinct quiet NaNs as Coq and checks both
  zero signs. [JSourceBitsNormalize.lean](JSourceBitsNormalize.lean) proves
  the repair using an explicit representation adapter.

## Results and assumptions

Let `d` be the word assigned to the Coq NaN constant. Require it to have
exponent 2047 and a nonzero fraction. Require `zero` and `neg_zero` to have
their standard encodings. For the SameValue result alone, the constants
for the two zeros need only be distinct. No injectivity assumption about
`Number.ofBits` is made.

| Predicate | Exact disagreement set | Word-based source | JS Number |
| --- | --- | --- | --- |
| ToBoolean(x) | x is a NaN other than d | true | false |
| StrictEquality(x,y) | x = y as words, x is a NaN other than d | true | false |
| SameValue(x,y) | x and y are distinct NaN words | false | true |

With `d = 0x7ff8000000000000`, use `0x7ff8000000000001` as the alternative
NaN. The two witnesses also show there is no single choice of d that
makes the predicates agree on every word. These are semantic inputs to
the declarations. No JavaScript source-level reachability of a particular
NaN payload is asserted.

`Bits.domain_iff` characterizes all input domains with simultaneous
agreement. No NaN except d can belong to such a domain. For SameValue
alone, at most one NaN may be present, even if it differs from d.
`Bits.normalize` replaces every NaN with d and leaves every other word
alone. `Bits.unique` shows this interpretation is forced if it must
preserve the decoded Number and give agreement on truth conversion.
`Bits.normalized_agreement` proves all three comparisons on the original
typed values and adapted source words. This describes a possible interface.
It does not change Flocq, the extracted interpreter or the historical rules,
or establish closure of arithmetic, parsing, heap operations or arbitrary
JavaScript programs under this interpretation.
