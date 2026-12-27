import Test262TypedArrayIndexRealm
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayIndexRealm.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_local : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);var saved=Object.getOwnPropertyDescriptor(view,0);$DETACHBUFFER(view.buffer);assert.throws(TypeError,function(){Object.defineProperty(view,0,saved);});},null,["passthrough"]);"# = some true := by kernel_rfl

theorem errors_foreign : checked r#"var foreign=$262.createRealm().global;testWithBigIntTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);var saved=Object.getOwnPropertyDescriptor(view,0);$DETACHBUFFER(view.buffer);assert.throws(foreign.TypeError,function(){foreign.Object.defineProperty(view,0,saved);});},null,["passthrough"]);"# = some true := by kernel_rfl

theorem errors_wrong_caller : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);var saved=Object.getOwnPropertyDescriptor(view,0);$DETACHBUFFER(view.buffer);assert.throws(TypeError,function(){foreign.Object.defineProperty(view,0,saved);});},null,["passthrough"]);"# = some false := by kernel_rfl

theorem errors_wrong_target : checked r#"var foreign=$262.createRealm().global;testWithBigIntTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);var saved=Object.getOwnPropertyDescriptor(view,0);$DETACHBUFFER(view.buffer);assert.throws(foreign.TypeError,function(){Object.defineProperty(view,0,saved);});},null,["passthrough"]);"# = some false := by kernel_rfl

theorem errors_zero : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);var saved=Object.getOwnPropertyDescriptor(view,-0);$DETACHBUFFER(view.buffer);assert.throws(TypeError,function(){Object.defineProperty(view,"-0",saved);});},null,["passthrough"]);"# = some true := by kernel_rfl

theorem errors_key : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);var saved=Object.getOwnPropertyDescriptor(view,0);$DETACHBUFFER(view.buffer);assert.throws(foreign.TypeError,function(){foreign.Object.defineProperty(view,8,saved);});},null,["passthrough"]);"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayIndexRealm.Controls

#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.errors_local
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.errors_foreign
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.errors_wrong_caller
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.errors_wrong_target
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.errors_zero
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.errors_key
