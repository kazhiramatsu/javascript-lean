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

theorem edge_fraction_true : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a[1.1],true); });"# = some (true,true) := by kernel_rfl

theorem edge_fraction_false : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a[1.1],false); });"# = some (false,false) := by kernel_rfl

theorem edge_fraction_type : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.throws(TypeError,()=>{delete a[1.1];}); });"# = some (false,false) := by kernel_rfl

theorem edge_negative_true : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a[-1],true); });"# = some (true,true) := by kernel_rfl

theorem edge_negative_false : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a[-1],false); });"# = some (false,false) := by kernel_rfl

theorem edge_negative_type : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.throws(TypeError,()=>{delete a[-1];}); });"# = some (false,false) := by kernel_rfl

theorem edge_past_true : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a[1],true); });"# = some (true,true) := by kernel_rfl

theorem edge_past_false : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a[1],false); });"# = some (false,false) := by kernel_rfl

theorem edge_past_type : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.throws(TypeError,()=>{delete a[1];}); });"# = some (false,false) := by kernel_rfl

theorem edge_noncanonical_true : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a["1.0"],true); });"# = some (true,true) := by kernel_rfl

theorem edge_noncanonical_false : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a["1.0"],false); });"# = some (false,false) := by kernel_rfl

theorem edge_noncanonical_type : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.throws(TypeError,()=>{delete a["1.0"];}); });"# = some (false,false) := by kernel_rfl

end JsProof.Test262.TypedArrayDelete.Controls

#print axioms JsProof.Test262.TypedArrayDelete.Controls.edge_fraction_true
#print axioms JsProof.Test262.TypedArrayDelete.Controls.edge_fraction_false
#print axioms JsProof.Test262.TypedArrayDelete.Controls.edge_fraction_type
#print axioms JsProof.Test262.TypedArrayDelete.Controls.edge_negative_true
#print axioms JsProof.Test262.TypedArrayDelete.Controls.edge_negative_false
#print axioms JsProof.Test262.TypedArrayDelete.Controls.edge_negative_type
#print axioms JsProof.Test262.TypedArrayDelete.Controls.edge_past_true
#print axioms JsProof.Test262.TypedArrayDelete.Controls.edge_past_false
#print axioms JsProof.Test262.TypedArrayDelete.Controls.edge_past_type
#print axioms JsProof.Test262.TypedArrayDelete.Controls.edge_noncanonical_true
#print axioms JsProof.Test262.TypedArrayDelete.Controls.edge_noncanonical_false
#print axioms JsProof.Test262.TypedArrayDelete.Controls.edge_noncanonical_type
