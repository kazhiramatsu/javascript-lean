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

theorem methods_poison : checked r#"var trap = { valueOf: function() { throw new Test262Error(); } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.fill(trap); }); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem methods_poison_wrong : checked r#"var trap = { valueOf: function() { throw new Test262Error(); } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(Test262Error, function() { view.fill(trap); }); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem methods_call : checked r#"var cb = function() { throw new Test262Error(); }; testWithBigIntTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.map(cb); }); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem methods_call_wrong : checked r#"var cb = function() { throw new Test262Error(); }; testWithBigIntTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(Test262Error, function() { view.map(cb); }); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem methods_badcmp : checked r#"testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.sort(0); }); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem methods_badcmp_wrong : checked r#"testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(RangeError, function() { view.sort(0); }); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem methods_order : checked r#"var cb = function() { throw new Test262Error(); }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.sort(cb); }); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem methods_order_wrong : checked r#"var cb = function() { throw new Test262Error(); }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(Test262Error, function() { view.sort(cb); }); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem methods_delegated : checked r#"testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.toString(); }); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem methods_delegated_wrong : checked r#"testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(RangeError, function() { view.toString(); }); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem methods_join : checked r#"let trap = { toString() { throw new Test262Error(); } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, () => { view.join(trap); }); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem methods_join_wrong : checked r#"let trap = { toString() { throw new Test262Error(); } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(Test262Error, () => { view.join(trap); }); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem methods_literal : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.indexOf(0n); }); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem methods_literal_wrong : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(RangeError, function() { view.indexOf(0n); }); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem methods_no_factory : checked r#"testWithTypedArrayConstructors(function(C) { const view = new C(0); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.keys(); }); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem methods_no_factory_wrong : checked r#"testWithTypedArrayConstructors(function(C) { const view = new C(0); $DETACHBUFFER(view.buffer); assert.throws(RangeError, function() { view.keys(); }); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

theorem methods_shared_operand : checked r#"var trap = { valueOf: function() { throw new Test262Error(); } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(TypeError, function() { view.copyWithin(trap, trap); }); }, null, null, ["immutable"]);"# = some true := by kernel_rfl

theorem methods_shared_operand_wrong : checked r#"var trap = { valueOf: function() { throw new Test262Error(); } }; testWithTypedArrayConstructors(function(C, make) { var view = new C(make(3)); $DETACHBUFFER(view.buffer); assert.throws(Test262Error, function() { view.copyWithin(trap, trap); }); }, null, null, ["immutable"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayDetach.Controls

#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_poison
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_poison_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_call
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_call_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_badcmp
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_badcmp_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_order
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_order_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_delegated
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_delegated_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_join
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_join_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_literal
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_literal_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_no_factory
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_no_factory_wrong
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_shared_operand
#print axioms JsProof.Test262.TypedArrayDetach.Controls.methods_shared_operand_wrong
