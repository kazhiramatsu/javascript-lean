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

theorem basic_read_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo = 5; assert.sameValue(a.foo, 5); });"# = some true := by kernel_rfl

theorem basic_read_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo = 5; assert.sameValue(a.foo, undefined); });"# = some false := by kernel_rfl

theorem basic_absent_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo = 5; assert.sameValue(Reflect.has(a, "bar"), false); });"# = some true := by kernel_rfl

theorem basic_absent_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo = 5; assert.sameValue(Reflect.has(a, "bar"), true); });"# = some false := by kernel_rfl

theorem basic_reflect_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {value: 7}); assert.sameValue(Reflect.set(a, "foo", 8), false); });"# = some true := by kernel_rfl

theorem basic_reflect_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {value: 7}); assert.sameValue(Reflect.set(a, "foo", 8), true); });"# = some false := by kernel_rfl

theorem basic_protected_ok : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {value: 7});assert.sameValue(Reflect.set(a, "foo", 8),false); assert.sameValue(a.foo, 7); });"# = some true := by kernel_rfl

theorem basic_protected_bad : checked r#"testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); Object.defineProperty(a, "foo", {value: 7});assert.sameValue(Reflect.set(a, "foo", 8),false); assert.sameValue(a.foo, 8); });"# = some false := by kernel_rfl

theorem basic_big_ok : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo = 5; assert.sameValue(a.foo, 5); });"# = some true := by kernel_rfl

theorem basic_big_bad : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo = 5; assert.sameValue(a.foo, 5n); });"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayOrdinary.Controls

#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.basic_read_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.basic_read_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.basic_absent_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.basic_absent_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.basic_reflect_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.basic_reflect_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.basic_protected_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.basic_protected_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.basic_big_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.basic_big_bad
