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

theorem host_pre_ok : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); a.foo = 5;$DETACHBUFFER(a.buffer); assert.sameValue(a.foo, 5); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem host_pre_bad : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); a.foo = 5;$DETACHBUFFER(a.buffer); assert.sameValue(a.foo, undefined); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem host_post_ok : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer);a.foo = 7; assert.sameValue(a.foo, 7); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem host_post_bad : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer);a.foo = 7; assert.sameValue(a.foo, undefined); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem host_big_ok : checked r#"testWithBigIntTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer);let s = Symbol("same"); let t = Symbol("same"); a[s] = 2; assert.sameValue(a[s], 2); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem host_big_bad : checked r#"testWithBigIntTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer);let s = Symbol("same"); let t = Symbol("same"); a[s] = 2; assert.sameValue(a[s], undefined); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem host_delete_ok : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer);a.foo=1; assert.sameValue(delete a.foo,true); assert.sameValue(a.foo, undefined); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem host_delete_bad : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer);a.foo=1; assert.sameValue(delete a.foo,true); assert.sameValue(a.foo, 1); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem host_get_ok : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer);Object.defineProperty(a,"foo",{get(){return 9;}}); assert.sameValue(a.foo, 9); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem host_get_bad : checked r#"testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(a.buffer);Object.defineProperty(a,"foo",{get(){return 9;}}); assert.sameValue(a.foo, undefined); }, null, ["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayOrdinary.Controls

#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.host_pre_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.host_pre_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.host_post_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.host_post_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.host_big_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.host_big_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.host_delete_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.host_delete_bad
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.host_get_ok
#print axioms JsProof.Test262.TypedArrayOrdinary.Controls.host_get_bad
