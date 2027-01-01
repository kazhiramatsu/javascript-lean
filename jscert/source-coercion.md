# Witness movement at two JSCert binders

These two rules bind a witness whose original type differs from the
type inferred for the corresponding Lean parameter. The equality premise
fixes the witness, so changing its type need not create a new choice.

| Pinned constructor | Original witness | Parameter in `JTyped` | Coercion at the use |
| --- | --- | --- | --- |
| [red_spec_binding_inst_function_decls_3_true](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L2689) | `Anew : attributes_data` | `v9 : descriptor` | `attributes_data_of` followed by `descriptor_of_attributes` |
| [red_spec_function_has_instance_3_eq](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3936) | `lv : object_loc` | `v3 : value` | `value_object` |

[JSourceCoercion.v](JSourceCoercion.v) uses both original constructors
as complete proof terms with explicit type ascriptions. The implicit
coercions are checked against the definitions in
[JsSyntax.v](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L455)
and [JsCommon.v](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCommon.v#L214).
For each moved equality the proof reconstructs a witness of the
original type and applies the original constructor to it.

## What the Lean proofs cover

* [Binder.move_Anew and Binder.move_lv](JSourceCoercion.lean) work even
  when the typed terms carry internal faults. They use the premise
  fixing the witness. Injectivity of the conversions is proved separately
  on actual data attributes and locations. No injectivity on arbitrary
  potentially faulty terms is required.
* [Binder.Anew_iff and Binder.lv_iff](JSourceCoercionFamily.lean) relate
  the complete local rule shapes, including both child judgments in
  order. `Binder.original_Anew` and `Binder.original_lv` use the actual
  unmodified `Typed.Family19` and `Typed.Family28` constructors.
* [Binder.orders](JSourceCoercionRun.lean) calculates the concrete patch
  from the configuration bit. A present value field carrying undefined
  is mandatory. Writable and enumerable are true. Configurable has the
  specified bit. The first child defines the global property, then the
  continuation receives that child's output. `Binder.execute` requires
  both child derivations. It makes no claim that a particular function
  declaration reaches this point. `Binder.self` is a complete leaf
  derivation for every address in the typed and execution relations.
* [Binder.legacy_gap](JSourceCoercionRaw.lean) proves that the earlier
  `JRules` guard has **no descriptor witness** in the concrete raw
  model. `attributes_data_intro` returns an attribute record, while the
  descriptor sort requires a field record. The location rule works in
  that same raw model. [Binder.supplement](JSourceCoercionSupplement.lean)
  constructs a witness of the correct sort and supplies it to
  `Erasure.Supplement` with the corrected coercions. It never changes the
  legacy rule.

`python3 source_coercion.py --check` verifies the lists of public proof
names and checks that the Coq source has one assumption report per
theorem. The two kernels check their own terms. The correspondence here
concerns the movement of these two witnesses within the indicated rules.
It does not establish equivalence of the complete semantics or of the
implementations of all other operations in the rules.
