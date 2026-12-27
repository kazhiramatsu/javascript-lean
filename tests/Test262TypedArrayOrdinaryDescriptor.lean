import Test262TypedArrayOrdinary
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayOrdinary.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem descriptor_update_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo = 5;Object.defineProperty(a, "foo", {value: 7}); assert.sameValue(Object.getOwnPropertyDescriptor(a, "foo").writable, true); });"# = some true := by kernel_rfl

theorem descriptor_update_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo = 5;Object.defineProperty(a, "foo", {value: 7}); assert.sameValue(Object.getOwnPropertyDescriptor(a, "foo").writable, false); });"# = some false := by kernel_rfl

theorem descriptor_locked_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {value: 7}); assert.sameValue(Object.getOwnPropertyDescriptor(a, "foo").writable, false); });"# = some true := by kernel_rfl

theorem descriptor_locked_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {value: 7}); assert.sameValue(Object.getOwnPropertyDescriptor(a, "foo").writable, true); });"# = some false := by kernel_rfl

theorem descriptor_hidden_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {value: 7}); assert.sameValue(Object.getOwnPropertyDescriptor(a, "foo").enumerable, false); });"# = some true := by kernel_rfl

theorem descriptor_hidden_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {value: 7}); assert.sameValue(Object.getOwnPropertyDescriptor(a, "foo").enumerable, true); });"# = some false := by kernel_rfl

theorem descriptor_accessor_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo = 5;Object.defineProperty(a, "foo", {get:function(){return 7;}}); assert.sameValue(a.foo, 7); });"# = some true := by kernel_rfl

theorem descriptor_accessor_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo = 5;Object.defineProperty(a, "foo", {get:function(){return 7;}}); assert.sameValue(a.foo, 5); });"# = some false := by kernel_rfl

theorem descriptor_get_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){a.foo;}); assert.sameValue(Reflect.has(a,"foo"), true); });"# = some true := by kernel_rfl

theorem descriptor_get_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){a.foo;}); assert.sameValue(Reflect.has(a,"foo"), false); });"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayOrdinary.Controls

#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.descriptor_update_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.descriptor_update_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.descriptor_locked_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.descriptor_locked_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.descriptor_hidden_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.descriptor_hidden_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.descriptor_accessor_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.descriptor_accessor_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.descriptor_get_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.descriptor_get_bad
