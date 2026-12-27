import Test262TypedArrayIndex
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayIndex.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem big_zero_ok : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let a = new C(make([5n])); assert.sameValue(a["0"], 5n); });"# = some true := by kernel_rfl

theorem big_zero_bad : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let a = new C(make([5n])); assert.sameValue(a["0"], 5); });"# = some false := by kernel_rfl

theorem big_bounds_ok : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let a = new C(make([3n, 5n])); assert.sameValue(Reflect.has(a, 2), false); });"# = some true := by kernel_rfl

theorem big_bounds_bad : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let a = new C(make([3n, 5n])); assert.sameValue(Reflect.has(a, 2), true); });"# = some false := by kernel_rfl

theorem big_integer_ok : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let a = new C(make(2)); assert.sameValue(a[1], 0n); });"# = some true := by kernel_rfl

theorem big_integer_bad : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let a = new C(make(2)); assert.sameValue(a[1], 0); });"# = some false := by kernel_rfl

theorem big_nan_ok : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let a = new C(make([5n])); assert.sameValue(a.NaN, undefined); });"# = some true := by kernel_rfl

theorem big_nan_bad : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let a = new C(make([5n])); assert.sameValue(a.NaN, 5n); });"# = some false := by kernel_rfl

theorem big_alias_ok : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let a = new C(make([8n, 7n])); assert.sameValue(a["1"], 7n); });"# = some true := by kernel_rfl

theorem big_alias_bad : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let a = new C(make([8n, 7n])); assert.sameValue(a["1"], 8n); });"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayIndex.Controls

#print axioms JsProof.Test262.TypedArrayIndex.Controls.big_zero_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.big_zero_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.big_bounds_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.big_bounds_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.big_integer_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.big_integer_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.big_nan_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.big_nan_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.big_alias_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.big_alias_bad
