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

theorem host_read_ok : checked r#"testWithTypedArrayConstructors(function(C) { var a = new C([8]); $DETACHBUFFER(a.buffer); assert.sameValue(a[0], undefined); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem host_read_bad : checked r#"testWithTypedArrayConstructors(function(C) { var a = new C([8]); $DETACHBUFFER(a.buffer); assert.sameValue(a[0], 8); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem host_own_ok : checked r#"testWithTypedArrayConstructors(function(C) { var a = new C([8]); $DETACHBUFFER(a.buffer); assert.sameValue(Object.getOwnPropertyDescriptor(a, "0"), undefined); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem host_own_bad : checked r#"testWithTypedArrayConstructors(function(C) { var a = new C([8]); $DETACHBUFFER(a.buffer); assert.sameValue(Object.getOwnPropertyDescriptor(a, "0"), 8); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem host_has_ok : checked r#"testWithTypedArrayConstructors(function(C) { var a = new C([8]); $DETACHBUFFER(a.buffer); assert.sameValue(Reflect.has(a,0), false); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem host_has_bad : checked r#"testWithTypedArrayConstructors(function(C) { var a = new C([8]); $DETACHBUFFER(a.buffer); assert.sameValue(Reflect.has(a,0), true); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem host_infinity_ok : checked r#"testWithTypedArrayConstructors(function(C) { var a = new C([8]); $DETACHBUFFER(a.buffer); assert.sameValue(a.Infinity, undefined); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem host_infinity_bad : checked r#"testWithTypedArrayConstructors(function(C) { var a = new C([8]); $DETACHBUFFER(a.buffer); assert.sameValue(a.Infinity, 8); }, null, ["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayIndex.Controls

#print axioms JsProof.Test262.TypedArrayIndex.Controls.host_read_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.host_read_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.host_own_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.host_own_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.host_has_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.host_has_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.host_infinity_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.host_infinity_bad
