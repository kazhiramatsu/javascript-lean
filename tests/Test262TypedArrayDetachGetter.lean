import Test262TypedArrayDetach
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayDetach.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem getter_size : checked r#"testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.sameValue(view.length, 0); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem getter_size_wrong : checked r#"testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.sameValue(view.length, 3); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem getter_zero_sign : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.sameValue(view.length, 0); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem getter_zero_sign_wrong : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.sameValue(view.length, -0); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem getter_byte_size : checked r#"testWithAllTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.sameValue(view.byteLength, 0); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem getter_byte_size_wrong : checked r#"testWithAllTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.sameValue(view.byteLength, 1); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem getter_offset : checked r#"testWithTypedArrayConstructors(function(C, make) { var base = make(24); var view = new C(base, 8, 1); $DETACHBUFFER(view.buffer); assert.sameValue(view.byteOffset, 0); }, null, ["arraybuffer"], ["immutable"]);"# = some true := by kernel_rfl

theorem getter_offset_wrong : checked r#"testWithTypedArrayConstructors(function(C, make) { var base = make(24); var view = new C(base, 8, 1); $DETACHBUFFER(view.buffer); assert.sameValue(view.byteOffset, 8); }, null, ["arraybuffer"], ["immutable"]);"# = some false := by kernel_rfl

theorem getter_tag : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.sameValue(view[Symbol.toStringTag], C.name); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem getter_tag_wrong : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.sameValue(view[Symbol.toStringTag], 0); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem getter_buffer : checked r#"testWithTypedArrayConstructors(function(C, make) { var base = make(24); var view = new C(base, 8, 1); $DETACHBUFFER(view.buffer); assert.sameValue(view.buffer, base); }, null, ["arraybuffer"], ["immutable"]);"# = some true := by kernel_rfl

theorem getter_buffer_wrong : checked r#"testWithTypedArrayConstructors(function(C, make) { var base = make(24); var view = new C(base, 8, 1); $DETACHBUFFER(view.buffer); assert.sameValue(view.buffer, view); }, null, ["arraybuffer"], ["immutable"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayDetach.Controls

#print axioms JsProof.Test262.TypedArrayDetach.Controls.getter_size
#print axioms JsProof.Test262.TypedArrayDetach.Controls.getter_size_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.getter_zero_sign
#print axioms JsProof.Test262.TypedArrayDetach.Controls.getter_zero_sign_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.getter_byte_size
#print axioms JsProof.Test262.TypedArrayDetach.Controls.getter_byte_size_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.getter_offset
#print axioms JsProof.Test262.TypedArrayDetach.Controls.getter_offset_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.getter_tag
#print axioms JsProof.Test262.TypedArrayDetach.Controls.getter_tag_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.getter_buffer
#print axioms JsProof.Test262.TypedArrayDetach.Controls.getter_buffer_wrong
