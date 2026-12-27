import Test262TypedArrayDelete
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayDelete.Controls

private def checked (source : String) : Option (Bool × Bool) :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check false ss,check true ss)
    | none => none
  | .error _ => none

theorem host_38_pass : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer); assert.sameValue(delete a[0],true); }, null, ["passthrough"]);"# = some (true,true) := by kernel_rfl

theorem host_38_denied : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer); assert.throws(TypeError,()=>{delete a[0];}); }, null, ["passthrough"]);"# = some (false,false) := by kernel_rfl

theorem host_40_pass : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer); assert.sameValue(delete a[-0],true); }, null, ["passthrough"]);"# = some (true,true) := by kernel_rfl

theorem host_40_denied : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer); assert.throws(TypeError,()=>{delete a[-0];}); }, null, ["passthrough"]);"# = some (false,false) := by kernel_rfl

theorem host_42_pass : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer); assert.sameValue(delete a["-0"],true); }, null, ["passthrough"]);"# = some (true,true) := by kernel_rfl

theorem host_42_denied : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer); assert.throws(TypeError,()=>{delete a["-0"];}); }, null, ["passthrough"]);"# = some (false,false) := by kernel_rfl

theorem host_44_pass : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer); assert.sameValue(delete a["0.1"],true); }, null, ["passthrough"]);"# = some (true,true) := by kernel_rfl

theorem host_44_denied : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer); assert.throws(TypeError,()=>{delete a["0.1"];}); }, null, ["passthrough"]);"# = some (false,false) := by kernel_rfl

theorem host_mixed : checked r#"testWithBigIntTypedArrayConstructors(function(C) { let a = new C(1); a.foo=5; $DETACHBUFFER(a.buffer); assert.sameValue(delete a["foo"],true);assert.sameValue(delete a[0],true); }, null, ["passthrough"]);"# = some (true,true) := by kernel_rfl

end JsProof.Test262.TypedArrayDelete.Controls

#print axioms JsProof.Test262.TypedArrayDelete.Controls.host_38_pass
#print axioms JsProof.Test262.TypedArrayDelete.Controls.host_38_denied
#print axioms JsProof.Test262.TypedArrayDelete.Controls.host_40_pass
#print axioms JsProof.Test262.TypedArrayDelete.Controls.host_40_denied
#print axioms JsProof.Test262.TypedArrayDelete.Controls.host_42_pass
#print axioms JsProof.Test262.TypedArrayDelete.Controls.host_42_denied
#print axioms JsProof.Test262.TypedArrayDelete.Controls.host_44_pass
#print axioms JsProof.Test262.TypedArrayDelete.Controls.host_44_denied
#print axioms JsProof.Test262.TypedArrayDelete.Controls.host_mixed
