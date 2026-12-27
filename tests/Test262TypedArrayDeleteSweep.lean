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

theorem sweep_strict : checked r#"testWithTypedArrayConstructors(function(C){var keys=["+1", "1.0"];keys.forEach((k)=>{let a=new C();TypedArray.prototype[k]=k;a[k]=k;assert.sameValue(delete a[k],true);Object.defineProperty(a,k,{get(){return k;}});assert.throws(TypeError,()=>{delete a[k];});delete TypedArray.prototype[k];});});"# = some (false,true) := by kernel_rfl

theorem sweep_sloppy : checked r#"testWithTypedArrayConstructors(function(C){var keys=["+1", "1.0"];keys.forEach((k)=>{let a=new C();TypedArray.prototype[k]=k;a[k]=k;assert.sameValue(delete a[k],true);Object.defineProperty(a,k,{get(){return k;}});assert.sameValue(delete a[k],false);delete TypedArray.prototype[k];});});"# = some (true,false) := by kernel_rfl

theorem sweep_wrong : checked r#"testWithTypedArrayConstructors(function(C){var keys=["+1", "1.0"];keys.forEach((k)=>{let a=new C();TypedArray.prototype[k]=k;a[k]=k;assert.sameValue(delete a[k],true);Object.defineProperty(a,k,{get(){return k;}});assert.sameValue(delete a[k],true);delete TypedArray.prototype[k];});});"# = some (false,false) := by kernel_rfl

end JsProof.Test262.TypedArrayDelete.Controls

#print axioms JsProof.Test262.TypedArrayDelete.Controls.sweep_strict
#print axioms JsProof.Test262.TypedArrayDelete.Controls.sweep_sloppy
#print axioms JsProof.Test262.TypedArrayDelete.Controls.sweep_wrong
