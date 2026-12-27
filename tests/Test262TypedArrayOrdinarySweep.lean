import Test262TypedArrayOrdinary
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayOrdinary.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem loop_absent_ok : checked r#"var ks = ["1.0", "+1"]; testWithTypedArrayConstructors(function(C){ks.forEach(function(k){let a=new C();  assert.sameValue(a[k], undefined); }); });"# = some true := by kernel_rfl

theorem loop_absent_bad : checked r#"var ks = ["1.0", "+1"]; testWithTypedArrayConstructors(function(C){ks.forEach(function(k){let a=new C();  assert.sameValue(a[k], 1); }); });"# = some false := by kernel_rfl

theorem loop_fill_ok : checked r#"var ks = ["1.0", "+1"]; testWithTypedArrayConstructors(function(C){ks.forEach(function(k){let a=new C(); a[k] = 8; assert.sameValue(a[k], 8); }); });"# = some true := by kernel_rfl

theorem loop_fill_bad : checked r#"var ks = ["1.0", "+1"]; testWithTypedArrayConstructors(function(C){ks.forEach(function(k){let a=new C(); a[k] = 8; assert.sameValue(a[k], 1); }); });"# = some false := by kernel_rfl

theorem loop_parent_ok : checked r#"var ks = ["1.0", "+1"]; testWithTypedArrayConstructors(function(C){ks.forEach(function(k){let a=new C(); TypedArray.prototype[k] = 9; assert.sameValue(a[k], 9); delete TypedArray.prototype[k]; }); });"# = some true := by kernel_rfl

theorem loop_parent_bad : checked r#"var ks = ["1.0", "+1"]; testWithTypedArrayConstructors(function(C){ks.forEach(function(k){let a=new C(); TypedArray.prototype[k] = 9; assert.sameValue(a[k], undefined); delete TypedArray.prototype[k]; }); });"# = some false := by kernel_rfl

theorem loop_shadow_ok : checked r#"var ks = ["1.0", "+1"]; testWithTypedArrayConstructors(function(C){ks.forEach(function(k){let a=new C(); TypedArray.prototype[k]=9; a[k]=8; assert.sameValue(a[k], 8); delete TypedArray.prototype[k]; }); });"# = some true := by kernel_rfl

theorem loop_shadow_bad : checked r#"var ks = ["1.0", "+1"]; testWithTypedArrayConstructors(function(C){ks.forEach(function(k){let a=new C(); TypedArray.prototype[k]=9; a[k]=8; assert.sameValue(a[k], 9); delete TypedArray.prototype[k]; }); });"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayOrdinary.Controls

#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.loop_absent_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.loop_absent_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.loop_fill_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.loop_fill_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.loop_parent_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.loop_parent_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.loop_shadow_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.loop_shadow_bad
