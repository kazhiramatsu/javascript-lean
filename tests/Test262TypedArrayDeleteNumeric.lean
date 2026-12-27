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

theorem numeric_integer_true : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a[0],true); });"# = some (false,false) := by kernel_rfl

theorem numeric_integer_false : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a[0],false); });"# = some (true,false) := by kernel_rfl

theorem numeric_integer_type : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.throws(TypeError,()=>{delete a[0];}); });"# = some (false,true) := by kernel_rfl

theorem numeric_zero_true : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a[-0],true); });"# = some (false,false) := by kernel_rfl

theorem numeric_zero_false : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a[-0],false); });"# = some (true,false) := by kernel_rfl

theorem numeric_zero_type : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.throws(TypeError,()=>{delete a[-0];}); });"# = some (false,true) := by kernel_rfl

theorem numeric_text_true : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a["-0"],true); });"# = some (true,true) := by kernel_rfl

theorem numeric_text_false : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a["-0"],false); });"# = some (false,false) := by kernel_rfl

theorem numeric_text_type : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.throws(TypeError,()=>{delete a["-0"];}); });"# = some (false,false) := by kernel_rfl

end JsProof.Test262.TypedArrayDelete.Controls

#print axioms JsProof.Test262.TypedArrayDelete.Controls.numeric_integer_true
#print axioms JsProof.Test262.TypedArrayDelete.Controls.numeric_integer_false
#print axioms JsProof.Test262.TypedArrayDelete.Controls.numeric_integer_type
#print axioms JsProof.Test262.TypedArrayDelete.Controls.numeric_zero_true
#print axioms JsProof.Test262.TypedArrayDelete.Controls.numeric_zero_false
#print axioms JsProof.Test262.TypedArrayDelete.Controls.numeric_zero_type
#print axioms JsProof.Test262.TypedArrayDelete.Controls.numeric_text_true
#print axioms JsProof.Test262.TypedArrayDelete.Controls.numeric_text_false
#print axioms JsProof.Test262.TypedArrayDelete.Controls.numeric_text_type
