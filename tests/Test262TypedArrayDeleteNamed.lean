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

theorem named_create : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a,"foo",{get(){return "foo";}});assert.throws(TypeError,()=>{delete a["foo"];}); });"# = some (false,true) := by kernel_rfl

theorem named_create_sloppy : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a,"foo",{get(){return "foo";}});assert.sameValue(delete a["foo"],false); });"# = some (true,false) := by kernel_rfl

theorem named_update : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo=5; Object.defineProperty(a,"foo",{get(){return "foo";}});assert.sameValue(delete a["foo"],true); });"# = some (true,true) := by kernel_rfl

theorem named_update_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo=5; Object.defineProperty(a,"foo",{get(){return "foo";}});assert.throws(TypeError,()=>{delete a["foo"];}); });"# = some (false,false) := by kernel_rfl

theorem named_missing : checked r#"testWithTypedArrayConstructors(function(C, make) { TypedArray.prototype.foo=42; let a = new C(make(1)); assert.sameValue(delete a["foo"],true); });"# = some (true,true) := by kernel_rfl

theorem named_remove : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo=5; assert.sameValue(delete a["foo"],true);assert.sameValue(delete a["foo"],true); });"# = some (true,true) := by kernel_rfl

theorem named_still : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a,"foo",{get(){return "foo";}});assert.throws(TypeError,()=>{delete a["foo"];});assert.throws(TypeError,()=>{delete a["foo"];}); });"# = some (false,true) := by kernel_rfl

end JsProof.Test262.TypedArrayDelete.Controls

#print axioms JsProof.Test262.TypedArrayDelete.Controls.named_create
#print axioms JsProof.Test262.TypedArrayDelete.Controls.named_create_sloppy
#print axioms JsProof.Test262.TypedArrayDelete.Controls.named_update
#print axioms JsProof.Test262.TypedArrayDelete.Controls.named_update_bad
#print axioms JsProof.Test262.TypedArrayDelete.Controls.named_missing
#print axioms JsProof.Test262.TypedArrayDelete.Controls.named_remove
#print axioms JsProof.Test262.TypedArrayDelete.Controls.named_still
