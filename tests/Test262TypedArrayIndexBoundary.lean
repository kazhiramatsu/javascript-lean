import Test262TypedArrayIndex
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayIndex.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow_assert : accepted "testWithTypedArrayConstructors(function(assert, make) { let a = new assert(make([5])); assert.sameValue(a[0], 5); });" = false := by kernel_rfl

theorem shadow_ta : accepted "testWithTypedArrayConstructors(function(TypedArray, make) { let a = new TypedArray(make([5])); assert.sameValue(a[0], 5); });" = false := by kernel_rfl

theorem shadow_helper : accepted "testWithTypedArrayConstructors(function(C, testWithTypedArrayConstructors) { let a = new C(testWithTypedArrayConstructors([5])); assert.sameValue(a[0], 5); });" = false := by kernel_rfl

theorem duplicate : accepted "testWithTypedArrayConstructors(function(C, C) { let a = new C(C([5])); assert.sameValue(a[0], 5); });" = false := by kernel_rfl

theorem early : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make([a])); assert.sameValue(a[0], 5); });" = false := by kernel_rfl

theorem other_ctor : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new Uint8Array(make([5])); assert.sameValue(a[0], 5); });" = false := by kernel_rfl

theorem kind : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5n])); assert.sameValue(a[0], 5); });" = false := by kernel_rfl

theorem range : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make([128])); assert.sameValue(a[0], 5); });" = false := by kernel_rfl

theorem holes : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make([, 5])); assert.sameValue(a[0], 5); });" = false := by kernel_rfl

theorem shared_size : accepted "testWithTypedArrayConstructors(function(C) { var b = new SharedArrayBuffer(C.BYTES_PER_ELEMENT * 1); let a = new C(b); a.set([2, 3]); assert.sameValue(a[1], 3); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem detach_wrong : accepted "testWithTypedArrayConstructors(function(C) { var a = new C([8]); $DETACHBUFFER(other.buffer); assert.sameValue(a[0], undefined); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem detach_twice : accepted "testWithTypedArrayConstructors(function(C) { var a = new C([8]); $DETACHBUFFER(a.buffer); $DETACHBUFFER(a.buffer); assert.sameValue(a[0], undefined); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem extra : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(a[0], 5); }); a = undefined;" = false := by kernel_rfl

theorem newline_throw : accepted "var proto = TypedArray.prototype; Object.defineProperty(proto, \"0\", {get:function(){throw\nnew Test262Error(\"wrong lookup\");}}); testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(a[0], 5); });" = false := by kernel_rfl

theorem newline_comment : accepted "var proto = TypedArray.prototype; Object.defineProperty(proto, \"0\", {get:function(){throw/*\r\n*/ new Test262Error(\"wrong lookup\");}}); testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(a[0], 5); });" = false := by kernel_rfl

theorem getter_effect : accepted "var proto = TypedArray.prototype; Object.defineProperty(proto, \"0\", {get:function(){alert(); throw new Test262Error(\"wrong lookup\");}}); testWithTypedArrayConstructors(function(C, make) { let a = new C(make([5])); assert.sameValue(a[0], 5); });" = false := by kernel_rfl

theorem early_descriptor : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make([8, 7])); let d = Object.getOwnPropertyDescriptor(a, 1); assert.sameValue(e.value, 7); });" = false := by kernel_rfl

theorem unobserved : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make([8, 7])); let d = Object.getOwnPropertyDescriptor(a, 1); assert.sameValue(a[0], 8); });" = false := by kernel_rfl

theorem other_sample : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make([8, 7])); let d = Object.getOwnPropertyDescriptor(b, 1); assert.sameValue(d.value, 7); });" = false := by kernel_rfl

theorem other_buffer : accepted "testWithTypedArrayConstructors(function(C) { var b = new SharedArrayBuffer(C.BYTES_PER_ELEMENT * 2); let a = new C(c); a.set([2, 3]); assert.sameValue(a[1], 3); }, null, [\"passthrough\"]);" = false := by kernel_rfl

end JsProof.Test262.TypedArrayIndex.Boundary

#print axioms JsProof.Test262.TypedArrayIndex.Boundary.shadow_assert
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.shadow_ta
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.shadow_helper
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.duplicate
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.early
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.other_ctor
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.kind
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.range
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.holes
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.shared_size
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.detach_wrong
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.detach_twice
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.extra
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.newline_throw
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.newline_comment
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.getter_effect
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.early_descriptor
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.unobserved
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.other_sample
#print axioms JsProof.Test262.TypedArrayIndex.Boundary.other_buffer
