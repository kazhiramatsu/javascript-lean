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

theorem stores_after : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);view[0]=45;assert.sameValue(view[0],undefined);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem stores_live : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);view[0]=37;assert.sameValue(view[0],37);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem stores_numeric_mismatch : checked r#"var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);view[0]=2n;},null,["passthrough"]);"# = some false := by kernel_rfl

theorem stores_big_mismatch : checked r#"var foreign=$262.createRealm().global;testWithBigIntTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);view[4]=9;},null,["passthrough"]);"# = some false := by kernel_rfl

theorem stores_big : checked r#"var foreign=$262.createRealm().global;testWithBigIntTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);view["-0"]=4n;assert.sameValue(Reflect.has(view,"-0"),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem stores_again : checked r#"var foreign=$262.createRealm().global;testWithBigIntTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign([3n,7n]);$DETACHBUFFER(view.buffer);view[1]=false;assert.sameValue(Object.getOwnPropertyDescriptor(view,1),undefined);},null,["passthrough"]);"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayIndexRealm.Controls

#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.stores_after
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.stores_live
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.stores_numeric_mismatch
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.stores_big_mismatch
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.stores_big
#print axioms JsProof.Test262.TypedArrayIndexRealm.Controls.stores_again
