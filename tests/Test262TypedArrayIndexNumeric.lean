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

theorem numeric_minus_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(a[-0], 5); });"# = some true := by kernel_rfl

theorem numeric_minus_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(a[-0], undefined); });"# = some false := by kernel_rfl

theorem numeric_string_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(a["-0"], undefined); });"# = some true := by kernel_rfl

theorem numeric_string_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(a["-0"], 5); });"# = some false := by kernel_rfl

theorem numeric_fraction_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(Reflect.has(a, "0.1"), false); });"# = some true := by kernel_rfl

theorem numeric_fraction_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(Reflect.has(a, "0.1"), true); });"# = some false := by kernel_rfl

theorem numeric_length_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(2)); assert.sameValue(a[1], 0); });"# = some true := by kernel_rfl

theorem numeric_length_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(2)); assert.sameValue(a[1], undefined); });"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayIndex.Controls

#print axioms JsProof.Test262.TypedArrayIndex.Controls.numeric_minus_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.numeric_minus_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.numeric_string_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.numeric_string_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.numeric_fraction_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.numeric_fraction_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.numeric_length_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.numeric_length_bad
