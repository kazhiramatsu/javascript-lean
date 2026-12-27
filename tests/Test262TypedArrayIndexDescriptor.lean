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

theorem descriptor_writable_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([8, 7])); let d = Object.getOwnPropertyDescriptor(a, 1); assert.sameValue(d.writable, true); });"# = some true := by kernel_rfl

theorem descriptor_writable_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([8, 7])); let d = Object.getOwnPropertyDescriptor(a, 1); assert.sameValue(d.writable, false); });"# = some false := by kernel_rfl

theorem descriptor_enumerable_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([8, 7])); let d = Object.getOwnPropertyDescriptor(a, 1); assert.sameValue(d.enumerable, true); });"# = some true := by kernel_rfl

theorem descriptor_enumerable_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([8, 7])); let d = Object.getOwnPropertyDescriptor(a, 1); assert.sameValue(d.enumerable, false); });"# = some false := by kernel_rfl

theorem descriptor_configurable_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([8, 7])); let d = Object.getOwnPropertyDescriptor(a, 1); assert.sameValue(d.configurable, true); });"# = some true := by kernel_rfl

theorem descriptor_configurable_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([8, 7])); let d = Object.getOwnPropertyDescriptor(a, 1); assert.sameValue(d.configurable, false); });"# = some false := by kernel_rfl

theorem descriptor_value_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([8, 7])); let d = Object.getOwnPropertyDescriptor(a, 1); assert.sameValue(d.value, 7); });"# = some true := by kernel_rfl

theorem descriptor_value_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([8, 7])); let d = Object.getOwnPropertyDescriptor(a, 1); assert.sameValue(d.value, 8); });"# = some false := by kernel_rfl

theorem descriptor_missing_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(Object.getOwnPropertyDescriptor(a,"-0"), undefined); });"# = some true := by kernel_rfl

theorem descriptor_missing_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(Object.getOwnPropertyDescriptor(a,"-0"), 0); });"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayIndex.Controls

#print axioms JsProof.Test262.TypedArrayIndex.Controls.descriptor_writable_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.descriptor_writable_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.descriptor_enumerable_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.descriptor_enumerable_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.descriptor_configurable_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.descriptor_configurable_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.descriptor_value_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.descriptor_value_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.descriptor_missing_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.descriptor_missing_bad
