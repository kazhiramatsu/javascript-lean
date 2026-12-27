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

theorem subarray_effect : checked r#"var left, right; var x = { valueOf: function() { left = true; return 5; } }; var y = { valueOf: function() { right = true; return 1; } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); left = false; right = false; $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.subarray(x, y); }); assert(left); assert(right); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem subarray_effect_wrong : checked r#"var left, right; var x = { valueOf: function() { left = true; return 5; } }; var y = { valueOf: function() { right = true; return 1; } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); left = false; right = false; $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.slice(x, y); }); assert(left); assert(right); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem subarray_offset : checked r#"var left, right; var x = { valueOf: function() { left = true; return 5; } }; var y = { valueOf: function() { right = true; return 1; } }; testWithTypedArrayConstructors(function(C, make) { var base = make(24); var view = new C(base, 8, 1); left = false; right = false; $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.subarray(x, y); }); assert(left); assert(right); }, null, ["arraybuffer"], ["immutable"]);"# = some true := by kernel_rfl

theorem subarray_offset_wrong : checked r#"var left, right; var x = { valueOf: function() { left = true; return 5; } }; var y = { valueOf: function() { right = true; return 1; } }; testWithTypedArrayConstructors(function(C, make) { var base = make(24); var view = new C(base, 8, 1); left = false; right = false; $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.copyWithin(x, y); }); assert(left); assert(right); }, null, ["arraybuffer"], ["immutable"]);"# = some false := by kernel_rfl

theorem subarray_big : checked r#"var left, right; var x = { valueOf: function() { left = true; return 5; } }; var y = { valueOf: function() { right = true; return 1; } }; testWithBigIntTypedArrayConstructors(function(C, make) { var view = new C(make(3)); left = false; right = false; $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.subarray(x, y); }); assert(left); assert(right); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem subarray_big_wrong : checked r#"var left, right; var x = { valueOf: function() { left = true; return 5; } }; var y = { valueOf: function() { right = true; return 1; } }; testWithBigIntTypedArrayConstructors(function(C, make) { var view = new C(make(3)); left = false; right = false; $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.sort(x, y); }); assert(left); assert(right); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayDetach.Controls

#print axioms JsProof.Test262.TypedArrayDetach.Controls.subarray_effect
#print axioms JsProof.Test262.TypedArrayDetach.Controls.subarray_effect_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.subarray_offset
#print axioms JsProof.Test262.TypedArrayDetach.Controls.subarray_offset_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.subarray_big
#print axioms JsProof.Test262.TypedArrayDetach.Controls.subarray_big_wrong
