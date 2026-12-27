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

theorem setter_throws_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {set:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){a.foo=1;}); assert.sameValue(a.foo, undefined); });"# = some true := by kernel_rfl

theorem setter_throws_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {set:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){a.foo=1;}); assert.sameValue(a.foo, 1); });"# = some false := by kernel_rfl

theorem setter_seen_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {set:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){a.foo=1;}); assert.sameValue(Reflect.has(a,"foo"), true); });"# = some true := by kernel_rfl

theorem setter_seen_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {set:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){a.foo=1;}); assert.sameValue(Reflect.has(a,"foo"), false); });"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayOrdinary.Controls

#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.setter_throws_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.setter_throws_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.setter_seen_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.setter_seen_bad
