import Test262TypedArrayIndex
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayIndex.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem poison_shared_ok : checked r#"testWithTypedArrayConstructors(function(C) { var b = new SharedArrayBuffer(C.BYTES_PER_ELEMENT * 2); let a = new C(b); a.set([2, 3]); assert.sameValue(a[1], 3); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem poison_shared_bad : checked r#"testWithTypedArrayConstructors(function(C) { var b = new SharedArrayBuffer(C.BYTES_PER_ELEMENT * 2); let a = new C(b); a.set([2, 3]); assert.sameValue(a[1], 2); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem poison_direct_ok : checked r#"var proto = TypedArray.prototype; Object.defineProperty(proto, "0", {get:function(){throw new Test262Error("wrong lookup");}}); testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(a[0], 5); });"# = some true := by kernel_rfl

theorem poison_direct_bad : checked r#"var proto = TypedArray.prototype; Object.defineProperty(proto, "0", {get:function(){throw new Test262Error("wrong lookup");}}); testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(a[0], undefined); });"# = some false := by kernel_rfl

theorem poison_missing_ok : checked r#"var proto = TypedArray.prototype; Object.defineProperty(proto, "0", {get:function(){throw new Test262Error("wrong lookup");}}); testWithTypedArrayConstructors(function(C, make) { let a = new C(make(0)); assert.sameValue(a[0], undefined); });"# = some true := by kernel_rfl

theorem poison_missing_bad : checked r#"var proto = TypedArray.prototype; Object.defineProperty(proto, "0", {get:function(){throw new Test262Error("wrong lookup");}}); testWithTypedArrayConstructors(function(C, make) { let a = new C(make(0)); assert.sameValue(a[0], 5); });"# = some false := by kernel_rfl

theorem poison_has_ok : checked r#"TypedArray.prototype["-0"] = true; testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(Reflect.has(a, "-0"), false); });"# = some true := by kernel_rfl

theorem poison_has_bad : checked r#"TypedArray.prototype["-0"] = true; testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(Reflect.has(a, "-0"), true); });"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayIndex.Controls

#print axioms JsProof.Test262.TypedArrayIndex.Controls.poison_shared_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.poison_shared_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.poison_direct_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.poison_direct_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.poison_missing_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.poison_missing_bad
#print axioms JsProof.Test262.TypedArrayIndex.Controls.poison_has_ok
#print axioms JsProof.Test262.TypedArrayIndex.Controls.poison_has_bad
