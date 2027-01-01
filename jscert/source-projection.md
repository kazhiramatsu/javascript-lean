# Source declarations and their Lean interpretations

This slice covers 24 helper definitions and 101 constructors of nine source
types. It also records 82 ground preallocations. It does not establish a
Coq-to-Lean equivalence for the full semantics. In particular, the Lean
proofs do not import or trust a Coq proof object.

## How to read the evidence

* `source_language.py` checks the digests of twelve files under
  [JSCert 891828c](https://github.com/jscert/jscert/tree/891828c11308350836cdb8e832e4d00ed3019d9c/coq).
  It reconstructs a closed subset of declaration syntax, checks argument
  and result sorts, and inserts the coercions declared for that subset.
  Six insertions use `value_prim`, and nine use `prim_bool`.
* `source_render.py` prints the same trees to Coq and Lean. In
  `JSourceCheck.v`, each constructor and external signature has a Coq type
  ascription. The 24 conversion lemmas compare the printed expressions to
  the definitions imported by `JsPreliminary`. The recursive string
  comparison is checked one unfolding at a time by splitting on both strings.
  Only a successful Coq build validates those conversion lemmas.
  `Print Assumptions` reports their actual dependencies. Source regeneration
  alone does not count as a successful Coq build.
* `JSourceDeclared.lean` and `JSourceSyntax.lean` are the Lean projection.
  `source-correspondence.csv` links each declaration's pinned source lines to
  its Coq lemma, Lean definition, concrete Lean theorem and conditions.
  The theorems compare existing operations at concrete inputs, including
  the representation of a value, type tag or heap entry. The Lean kernel
  checks these theorems independently. The connection between source trees
  and the two printers remains an audited translation boundary.
* `source-assumptions.csv` inventories 37 parameters, two axioms, one
  admitted instance, 25 coercions and four Flocq definitions in the selected
  files. The `tokens` field is a lexer reconstruction. The 14 fields of
  `External` occur syntactically in the projected helpers. The dependency
  column also follows calls between those helpers. External libraries,
  implicit typeclass evidence and other Coq files are outside that scan.
  In particular, `number_comparable` is admitted in the source, and the
  Lean projection uses its own `DecidableEq` on the carrier. The Coq parser
  and its choice principle receive no Lean implementation here.

## Representation and assumptions

* A Coq string is represented by a list of bytes. Each byte maps to one
  UTF-16 unit with the same value. The map is injective. A UTF-8 byte
  sequence for a non-ASCII code point is not decoded. `substring` requires
  nonnegative indices and counts because the source uses absolute values.
  The signed counterexample in `JRestoreStringTests` concerns this boundary.
* `source-locations.csv` lists the 74 names resolved by `pre` in the
  initial state and eight further names for which lookup yields a fault.
  Reserving a distinct mathematical address does not create an object.
  `addressInjective`, `addressFresh` and `allocationExtends` prove the
  separation and the local allocation step. `nativeInitialized` checks
  `name` on all six native error prototypes in the actual initial heap,
  including the data descriptor flags.
* `Encoding` assumes that the number carrier being interpreted embeds
  injectively into the Lean Number type. That type distinguishes signed
  zeros and identifies all NaNs. `Constants` specifies the two zeros and
  the designated NaN. `Numerals` adds one and `Limits` the two infinities.
  `payloadCollapse` provides a counterexample when two input NaNs are
  represented as one Number. No injective map from unquotiented Flocq
  binary64 with arbitrary NaN payloads is asserted.
* `Reads` and `Writes` specify parser and formatter agreement only on the
  operands where conversion is actually performed. The all-string parser
  in `external` witnesses consistency by choosing the existing Lean parser.
  This proves satisfiability of the interface and does not certify that
  parser against a JavaScript grammar. `badParser` changes the interpretation
  of the empty string and obtains different results.
* `ByteOrder` requires order preservation of `int_of_char` on bytes.
  `FiniteLess` relates `lt_bool` only on finite numbers. The NaN, infinity
  and signed-zero paths are proved separately. `badAlphabet` exhibits
  reversed expectations if the code map is constant. The same-type
  comparison requires both operand tags to match. `mismatchedTag` shows
  why the condition cannot be dropped.
* `IntegerParts` states the needed facts for sign, absolute value, floor
  on nonnegative finite values, and multiplication by either unit. The Lean
  proof derives truncation including the sign of zero. It gives no general
  proof of Flocq multiplication or host floating-point arithmetic.
  `witnessed`, `available`, `castPrimitive`, `orderedPrimitive` and
  `signedZero` give an explicit model of the relevant conditions and a
  negative half case. Off-domain values of the witness functions are
  arbitrary and never used to assert an additional source law.
* `JSourceEqualRules.lean` proves that the original same-type and
  different-type rules admit both Boolean answers for `null == null`.
  The two answers carry distinct payloads in the same initial heap. The
  [relation](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1396-L1413)
  omits the type disequality required by the
  [interpreter](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1559-L1566).
  The repaired execution relation retains the true derivation and excludes
  the false branch at this guard. This is a result on intermediate
  judgments. It does not assert global determinism or reachability through
  the JavaScript parser.

## Replay

From the JSCert directory, point `JSROOT` to the pinned checkout containing
`coq/`. The source check and its synthetic mutation controls are

```sh
python3 source_projection.py "$JSROOT" --check
python3 test_source_projection.py "$JSROOT"
python3 source_projection.py modules
```

The replay pipeline uses `--write` in a fresh staging directory and
compares each output against its checked-in counterpart. The module list
includes `JSourceAudit`, whose result is checked against the complete
theorem inventory. The Coq and Lean runs have separate prerequisites
and separate outcomes. A change to a Coq declaration, including a
type-correct change to a branch, must update both generated projections.
