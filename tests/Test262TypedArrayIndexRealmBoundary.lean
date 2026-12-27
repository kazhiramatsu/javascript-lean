import Test262TypedArrayIndexRealm
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayIndexRealm.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem local_ctor : accepted "var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new C(1);$DETACHBUFFER(view.buffer);assert.sameValue(view[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem shadow : accepted "var $262=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=$262[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(view[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem helper : accepted "var typedArrayConstructors=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=typedArrayConstructors[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(view[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem builtin : accepted "var Object=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=Object[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(view[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem name : accepted "var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.length];var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(view[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem other : accepted "var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign.Different;var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(view[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem host : accepted "var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(Foreign.buffer);assert.sameValue(view[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem duplicate : accepted "var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);$DETACHBUFFER(view.buffer);assert.sameValue(view[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem passthrough : accepted "var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(view[0],undefined);},null,[\"array\"]);" = false := by kernel_rfl

theorem after : accepted "var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);var saved=Object.getOwnPropertyDescriptor(view,0);assert.throws(TypeError,function(){Object.defineProperty(view,0,saved);});},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem aliased : accepted "var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);var view=Object.getOwnPropertyDescriptor(view,0);$DETACHBUFFER(view.buffer);assert.throws(TypeError,function(){Object.defineProperty(view,0,view);});},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem unused : accepted "var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);var saved=Object.getOwnPropertyDescriptor(view,0);$DETACHBUFFER(view.buffer);assert.sameValue(view[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem intervening : accepted "var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);var saved=Object.getOwnPropertyDescriptor(view,0);$DETACHBUFFER(view.buffer);saved.value=101;assert.throws(TypeError,function(){Object.defineProperty(view,0,saved);});},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem wrong : accepted "var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);var saved=Object.getOwnPropertyDescriptor(view,0);$DETACHBUFFER(view.buffer);assert.throws(TypeError,function(){Object.defineProperty(Foreign,0,saved);});},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem parse_all : accepted "var foreign=$262.createRealm().global;testWithTypedArrayConstructors(function(C){var Foreign=foreign[C.name];var view=new Foreign(1);$DETACHBUFFER(view.buffer);assert.sameValue(view[0],undefined);},null,[\"passthrough\"]);other();" = false := by kernel_rfl

end JsProof.Test262.TypedArrayIndexRealm.Boundary

#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.local_ctor
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.shadow
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.helper
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.builtin
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.name
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.other
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.host
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.duplicate
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.passthrough
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.after
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.aliased
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.unused
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.intervening
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.wrong
#print axioms JsProof.Test262.TypedArrayIndexRealm.Boundary.parse_all
