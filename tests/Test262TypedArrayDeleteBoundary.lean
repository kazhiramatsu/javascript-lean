import Test262TypedArrayDelete
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayDelete.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow : accepted "testWithTypedArrayConstructors(function(C, make) { let C = new C(make(1)); assert.sameValue(delete a[0],true); });" = false := by kernel_rfl

theorem wrong_receiver : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete b[0],true); });" = false := by kernel_rfl

theorem wrong_error : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.throws(Test262Error,()=>{delete a[0];}); });" = false := by kernel_rfl

theorem wrong_offset : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a[0. 1],true); });" = false := by kernel_rfl

theorem shadow_global : accepted "testWithTypedArrayConstructors(function(C, make) { let TypedArray = new C(make(1)); assert.sameValue(delete TypedArray[0],true); });" = false := by kernel_rfl

theorem wrong_detach : accepted "testWithTypedArrayConstructors(function(C) { let a = new C(1); $DETACHBUFFER(b.buffer); assert.sameValue(delete a[0],true); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem shared_detach : accepted "testWithTypedArrayConstructors(function(C) { var b=new SharedArrayBuffer(C.BYTES_PER_ELEMENT * 1); let a=new C(b); $DETACHBUFFER(a.buffer); assert.sameValue(delete a[0],true); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem shared_wrong : accepted "testWithTypedArrayConstructors(function(C) { var b=new SharedArrayBuffer(C.BYTES_PER_ELEMENT * 1); let a=new C(d); assert.sameValue(delete a[0],true); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem unmapped : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(another(1)); assert.sameValue(delete a[0],true); });" = false := by kernel_rfl

theorem shadow_factory : accepted "testWithTypedArrayConstructors(function(C, C) { let a = new C(C(1)); assert.sameValue(delete a[0],true); });" = false := by kernel_rfl

theorem extra : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); assert.sameValue(delete a[0],true); }); alert(1);" = false := by kernel_rfl

theorem duplicate : accepted "testWithTypedArrayConstructors(function(C, make) { let p=TypedArray.prototype;  let d={configurable:true,get(){throw new Test262Error(\"read\");}}; Object.defineProperties(p,{[\"-1\"]:d,[\"-1\"]:d,}); let a = new C(make(1)); assert.sameValue(delete a[0],true); });" = false := by kernel_rfl

theorem poison_shadow : accepted "testWithTypedArrayConstructors(function(C, make) { let p=TypedArray.prototype;  let p={configurable:true,get(){throw new Test262Error(\"read\");}}; Object.defineProperties(p,{[\"-1\"]:p,[\"1\"]:p,}); let a = new C(make(1)); assert.sameValue(delete a[0],true); });" = false := by kernel_rfl

theorem poison_order : accepted "testWithTypedArrayConstructors(function(C, make) { let p=TypedArray.prototype;  let d={configurable:false,get(){throw new Test262Error(\"read\");}}; Object.defineProperties(p,{[\"-1\"]:d,[\"1\"]:d,}); let a = new C(make(1)); assert.sameValue(delete a[0],true); });" = false := by kernel_rfl

theorem line_throw : accepted "testWithTypedArrayConstructors(function(C, make) { let p=TypedArray.prototype;  let d={configurable:true,get(){throw\nnew Test262Error(\"read\");}}; Object.defineProperties(p,{[\"-1\"]:d,[\"1\"]:d,}); let a = new C(make(1)); assert.sameValue(delete a[0],true); });" = false := by kernel_rfl

theorem loop_alias : accepted "testWithTypedArrayConstructors(function(C){var keys=[\"+1\", \"1.0\"];other.forEach((k)=>{let a=new C();TypedArray.prototype[k]=k;a[k]=k;assert.sameValue(delete a[k],true);Object.defineProperty(a,k,{get(){return k;}});assert.sameValue(delete a[k],true);delete TypedArray.prototype[k];});});" = false := by kernel_rfl

theorem loop_rebind : accepted "testWithTypedArrayConstructors(function(C){var keys=[\"+1\", \"1.0\"];keys.forEach((C)=>{let a=new C();TypedArray.prototype[k]=k;a[k]=k;assert.sameValue(delete a[k],true);Object.defineProperty(a,k,{get(){return k;}});assert.sameValue(delete a[k],true);delete TypedArray.prototype[k];});});" = false := by kernel_rfl

theorem loop_return : accepted "testWithTypedArrayConstructors(function(C){var keys=[\"+1\", \"1.0\"];keys.forEach((k)=>{let a=new C();TypedArray.prototype[k]=k;a[k]=k;assert.sameValue(delete a[k],true);Object.defineProperty(a,k,{get(){return other;}});assert.sameValue(delete a[k],true);delete TypedArray.prototype[k];});});" = false := by kernel_rfl

theorem arrows : accepted "testWithTypedArrayConstructors(function(C){var keys=[\"+1\", \"1.0\"];keys.forEach((k)\n=>{let a=new C();TypedArray.prototype[k]=k;a[k]=k;assert.sameValue(delete a[k],true);Object.defineProperty(a,k,{get(){return k;}});assert.sameValue(delete a[k],true);delete TypedArray.prototype[k];});});" = false := by kernel_rfl

theorem bare : accepted "testWithTypedArrayConstructors(function(C, make) { let a = new C(make(1)); a.foo=3; });" = false := by kernel_rfl

end JsProof.Test262.TypedArrayDelete.Boundary

#print axioms JsProof.Test262.TypedArrayDelete.Boundary.shadow
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.wrong_receiver
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.wrong_error
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.wrong_offset
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.shadow_global
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.wrong_detach
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.shared_detach
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.shared_wrong
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.unmapped
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.shadow_factory
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.extra
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.duplicate
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.poison_shadow
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.poison_order
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.line_throw
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.loop_alias
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.loop_rebind
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.loop_return
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.arrows
#print axioms JsProof.Test262.TypedArrayDelete.Boundary.bare
