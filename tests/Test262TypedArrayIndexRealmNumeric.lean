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

theorem numeric_read : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(view[0],undefined);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem numeric_retained : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(view[0],0);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem numeric_has : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(Reflect.has(view,"0"),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem numeric_exists : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(Reflect.has(view,0),true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem numeric_delete : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(delete view["-0"],true);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem numeric_deleted : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(delete view[0],false);},null,["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayIndexRealm.Controls

#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.numeric_read
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.numeric_retained
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.numeric_has
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.numeric_exists
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.numeric_delete
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.numeric_deleted
