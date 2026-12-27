import Test262TypedArrayDetach
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayDetach.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem without_helper : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3));  assert.throws(TypeError, function() { view.keys(); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem raw_host : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $262.detachArrayBuffer(view.buffer); assert.throws(TypeError, function() { view.keys(); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem double_detach : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.keys(); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem wrong_buffer : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view); assert.throws(TypeError, function() { view.keys(); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem shadow_detach : accepted "testWithTypedArrayConstructors(function(C, make) { var $DETACHBUFFER = new C(make(3)); $DETACHBUFFER($DETACHBUFFER.buffer); assert.throws(TypeError, function() { $DETACHBUFFER.keys(); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem shadow_helper : accepted "testWithTypedArrayConstructors(function(C, make) { var testWithTypedArrayConstructors = new C(make(3)); $DETACHBUFFER(testWithTypedArrayConstructors.buffer); assert.throws(TypeError, function() { testWithTypedArrayConstructors.keys(); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem shadow_param : accepted "testWithTypedArrayConstructors(function(C, make) { var make = new C(make(3)); $DETACHBUFFER(make.buffer); assert.throws(TypeError, function() { make.keys(); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem shadow_global : accepted "var view = function() { throw new Test262Error(); }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.sort(view); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem unbound : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.sort(cb); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem wrong_factory : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(bad(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.keys(); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem selector : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.keys(); }); }, null, null, [\"resizable\"]);" = false := by kernel_rfl

theorem missing_exclusion : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.keys(); }); }, null, null);" = false := by kernel_rfl

theorem bad_region : accepted "testWithTypedArrayConstructors(function(C, make) { var base = make(24); var view = new C(base, 8, 1); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.keys(); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem flags_not_reset : accepted "var left, right; var x = { valueOf: function() { left = true; return 5; } }; var y = { valueOf: function() { right = true; return 1; } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.subarray(x, y); }); assert(left); assert(right); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem flags_not_checked : accepted "var left, right; var x = { valueOf: function() { left = true; return 5; } }; var y = { valueOf: function() { right = true; return 1; } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); left = false; right = false; $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.subarray(x, y); }); assert(left); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem flag_alias : accepted "var left, right; var x = { valueOf: function() { left = true; return 5; } }; var y = { valueOf: function() { right = true; return 1; } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); left = false; right = false; $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.subarray(x, x); }); assert(left); assert(right); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem order : accepted "var left, right; var x = { valueOf: function() { left = true; return 5; } }; var y = { valueOf: function() { right = true; return 1; } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); left = false; right = false; $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.subarray(y, x); }); assert(left); assert(right); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem return_break : accepted "var left, right; var x = { valueOf: function() { left = true; return/*\n*/5; } }; var y = { valueOf: function() { right = true; return 1; } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); left = false; right = false; $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.subarray(x, y); }); assert(left); assert(right); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem extra_statement : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.sameValue(view.length, 0); }, null, null, [\"immutable\"]); throw 2;" = false := by kernel_rfl

theorem string_key : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.sameValue(view[\"[Symbol.toStringTag]\"], 0); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem split_arrow : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () = > { view.keys(); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem newline_arrow : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () \n=> { view.keys(); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

theorem space_before_n : accepted "testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.includes(0 n); }); }, null, null, [\"immutable\"]);" = false := by kernel_rfl

end JsProof.Test262.TypedArrayDetach.Boundary

#print axioms JsProof.Test262.TypedArrayDetach.Boundary.without_helper
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.raw_host
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.double_detach
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.wrong_buffer
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.shadow_detach
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.shadow_helper
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.shadow_param
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.shadow_global
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.unbound
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.wrong_factory
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.selector
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.missing_exclusion
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.bad_region
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.flags_not_reset
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.flags_not_checked
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.flag_alias
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.order
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.return_break
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.extra_statement
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.string_key
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.split_arrow
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.newline_arrow
#print axioms JsProof.Test262.TypedArrayDetach.Boundary.space_before_n
