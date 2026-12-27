import Test262TypedArrayUpdate
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayUpdate.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem read_only : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(a[0],0);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem qualified : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));window.a[0]=2;assert.sameValue(a[0],2);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem builtin : accepted "testWithTypedArrayConstructors(function(C,make){const Object=new C(make(2));Object[0]=2;assert.sameValue(Object[0],2);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem alias : accepted "testWithTypedArrayConstructors(function(C,a){const a=new C(make(2));a[0]=2;assert.sameValue(a[0],2);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem helper : accepted "testWithTypedArrayConstructors(function(C,testWithTypedArrayConstructors){const a=new C(testWithTypedArrayConstructors(2));a[0]=2;assert.sameValue(a[0],2);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem captured_twice : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const old=Object.getOwnPropertyDescriptor(a,0);const old=Object.getOwnPropertyDescriptor(a,0);a[0]=4;},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem late : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,1,old),true);const old=Object.getOwnPropertyDescriptor(a,0);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem alias_outer : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const C={valueOf(){throw new Test262Error();}};a[0]=2;},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem shadow_error : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const Test262Error={valueOf(){throw new Test262Error();}};a[0]=2;},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem mismatched_owner : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Object.defineProperty(a,0,{value:3}),true);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem duplicate : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{value:0,value:1}),true);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem incompatible : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{value:1,get:function(){}}),false);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem spread : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{...d,value:1}),true);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem callback : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{get:function(){a[0]=1;}}),false);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem shadow_setter : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{set:function(eval){}}),false);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem restricted : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{get:function(){return/*\r\n*/2;}}),false);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem unbound : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[0]=x;},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem wrong_receiver : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.set(a,0,1,{}),true);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem mismatched_factory : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(C(2));a[0]=2;assert.sameValue(a[0],2);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem immutable_only : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[0]=2;assert.sameValue(a[0],2);},null,[\"immutable\"]);" = false := by kernel_rfl

theorem wrong_filter : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[0]=2;assert.sameValue(a[0],2);},null,null,[\"buffer\"]);" = false := by kernel_rfl

theorem missing_asi : accepted "var k=Symbol() testWithBigIntTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.throws(TypeError,function(){a[0]=k;});},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem template : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[0]=`x`;},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem tail : accepted "testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));a[0]=2;assert.sameValue(a[0],2);},null,null,[\"immutable\"]);a[1]=3;" = false := by kernel_rfl

end JsProof.Test262.TypedArrayUpdate.Boundary

#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.read_only
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.qualified
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.builtin
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.alias
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.helper
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.captured_twice
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.late
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.alias_outer
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.shadow_error
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.mismatched_owner
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.duplicate
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.incompatible
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.spread
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.callback
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.shadow_setter
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.restricted
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.unbound
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.wrong_receiver
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.mismatched_factory
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.immutable_only
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.wrong_filter
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.missing_asi
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.template
#print axioms JsProof.Test262.TypedArrayUpdate.Boundary.tail
