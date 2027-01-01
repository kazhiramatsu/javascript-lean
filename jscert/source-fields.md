# Existing properties and the two NaN payloads

The source declaration `same_value` treats different NaN payloads as
different values. This has consequences in
[DefineOwnProperty](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1991-L2048).
For an existing data property with writable and configurable both false,
request only a change of value from q0 to q1. These numbers differ in the
lowest payload bit. Use a false Throw flag.

| System | Internal continuation | Result | Final state |
| --- | --- | --- | --- |
| Coq `SourceFields.mismatch` | `spec_object_define_own_prop_3` | false can be derived | Same state |
| Lean `Field.mismatch` and `Field.no_false` | Same step after projecting the two words to `Number` | true is derived, false is excluded for clean inputs | Same state |

The [Coq derivation](JSourceFields.v) requires the two distinguished zeros
to be distinct. This is an explicit hypothesis because JSCert declares
the constants as parameters. It passes q0 as the old value. It uses
`red_spec_object_define_own_prop_3_not_include`, the step 7 continuation,
the data branch and step 10a rejection. The final two rules return false.
This establishes one reduction of the source rules. It does not assert
determinism of the original semantics.

In [JSourceFieldsRun](JSourceFieldsRun.lean), the two words decode to one
JavaScript Number. The complete existing descriptor therefore contains
the proposed descriptor. Step 6 returns true. For genuinely unequal
numbers the same proof file derives false and gives a separate rule
passing through the TypeError outcome when Throw is true and error
construction succeeds. The zero-sign example takes the rejection branch.
See [the binary64 boundary](source-bits.md) for the Coq dependencies and
the exact words.

## Proofs beyond the witness

* [Field.change_diff](JSourceFieldsData.lean) isolates exactly when the
  illegal-data-change guard differs for a value-only patch. The property
  must be non-configurable and non-writable, and the two words must be
  different NaNs. The raw word predicate is explicit in this theorem.
* [Field.define_iff](JSourceFieldsRules.lean) characterizes successful
  ordinary updates at an existing property using the guard operators of
  the typed execution layer. It applies to data and accessor descriptors,
  configurable as well as frozen, with any subset of fields present.
  It includes descriptor validity and the repaired type-switch guard.
  The conversion of a JS object to a descriptor, including a callability
  check for a supplied accessor, precedes this layer.
* [Field.all_outcomes](JSourceFieldsOnly.lean) uses
  [the full head classification](JSiteDispatch.lean). It excludes the
  abort route and every unrelated rule family. Within family 14 it
  recovers the supplied attributes and descriptor from the exact input
  operands. Once the included-fields guard holds, the missing and
  non-inclusion branches cannot apply. This makes the result unique.
  The term arguments have to be clean to rule out propagated faults.
* [Field.observe](JSourceFieldsOrdinary.lean) obtains the typed property
  guard from an actual lookup and shows that the ordinary update returns
  the same object, including the original property ordering.
  [Field.global_application](JSourceFieldsInitial.lean) discharges the
  conditions on the fully linked initial Lean state for its `NaN` property.
  It then proves uniqueness at the internal continuation. It does not
  invoke a JS parser, claim evaluation of an enclosing script or require
  that a JS program can expose a particular NaN payload.

`python3 source_fields.py --check` checks the public Lean theorem and
Coq name inventories. The Lean kernel and the historical Coq compiler
check their respective proof files separately. The name check makes no
claim that the two reductions are equivalent.
