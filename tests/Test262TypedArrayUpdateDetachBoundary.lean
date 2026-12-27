import Test262TypedArrayUpdateDetach
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayUpdateDetach.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem wrong_host : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,0,{valueOf(){$262.detachArrayBuffer(a.buffer);mark=true;return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem wrong_base : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(C.buffer);mark=true;return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem duplicate : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(a.buffer);$DETACHBUFFER(a.buffer);mark=true;return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem movement : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,0,{valueOf(){mark=true;$DETACHBUFFER(a.buffer);;return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem constant : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);const mark=false;const answer=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem capture_name : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const mark=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem unbound : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(a.buffer);missing=true;return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem bad_call : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(C,0,{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem extra_receiver : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4;}},{});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem wrong_query : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4;}});assert.sameValue(answer,true);assert.sameValue(C[0],undefined);assert.sameValue(mark,true);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem late_return : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return/*\n*/4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);assert.sameValue(mark,true);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem unobserved : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let mark=false;const answer=Reflect.set(a,0,{valueOf(){$DETACHBUFFER(a.buffer);mark=true;return 4;}});assert.sameValue(answer,true);assert.sameValue(a[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem wrong_descriptor : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);const d={value:{valueOf(){$DETACHBUFFER(a.buffer);return 4;}}};assert.sameValue(Reflect.defineProperty(a,0,a),true);assert.sameValue(a[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem wrong_intrinsic : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);const d={value:{valueOf(){$DETACHBUFFER(a.buffer);return 4;}}};assert.sameValue(Object.defineProperty(a,0,d),true);assert.sameValue(a[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem duplicate_field : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);const d={value:0,value:{valueOf(){$DETACHBUFFER(a.buffer);return 4;}}};assert.sameValue(Reflect.defineProperty(a,0,d),true);assert.sameValue(a[0],undefined);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem outside_filter : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let original=Object.getOwnPropertyDescriptor(a,0);$DETACHBUFFER(a.buffer);assert.throws(TypeError,function(){Object.defineProperty(a,0,original);});},null,[\"array\"]);" = false := by kernel_rfl

theorem bad_desc_variable : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let C=Object.getOwnPropertyDescriptor(a,0);$DETACHBUFFER(a.buffer);assert.throws(TypeError,function(){Object.defineProperty(a,0,original);});},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem partial_global : accepted "let old={value:1};testWithTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);assert.sameValue(Reflect.defineProperty(a,0,old),false);},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem ordinary : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let original=Object.getOwnPropertyDescriptor(a,0);assert.throws(TypeError,function(){Object.defineProperty(a,0,original);});},null,[\"passthrough\"]);" = false := by kernel_rfl

theorem tail : accepted "testWithTypedArrayConstructors(function(C){let a=new C(1);let original=Object.getOwnPropertyDescriptor(a,0);$DETACHBUFFER(a.buffer);assert.throws(TypeError,function(){Object.defineProperty(a,0,original);});},null,[\"passthrough\"]);foo();" = false := by kernel_rfl

end JsProof.Test262.TypedArrayUpdateDetach.Boundary

#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.wrong_host
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.wrong_base
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.duplicate
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.movement
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.constant
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.capture_name
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.unbound
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.bad_call
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.extra_receiver
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.wrong_query
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.late_return
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.unobserved
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.wrong_descriptor
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.wrong_intrinsic
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.duplicate_field
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.outside_filter
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.bad_desc_variable
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.partial_global
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.ordinary
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Boundary.tail
