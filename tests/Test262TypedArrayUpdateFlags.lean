import Test262TypedArrayUpdate
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayUpdate.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem flags_locked : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{value:9,writable:false}),false);assert.sameValue(a[0],0);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem flags_locked_write : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{value:9,writable:false}),false);assert.sameValue(a[0],9);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem flags_accessor : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.throws(TypeError,function(){Object.defineProperty(a,0,{get:function(){return 2;}});});assert.sameValue(a[0],0);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem flags_get : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{get:function(){return 2;}}),true);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem flags_set : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{set:function(x){},}),false);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem flags_partial : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.throws(TypeError,function(){Object.defineProperty(a,0,{enumerable:false});});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem flags_reflect : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.throws(TypeError,function(){Reflect.defineProperty(a,0,{enumerable:false});});},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem flags_mismatch : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{value:1,configurable:false}),false);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem flags_natural : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.sameValue(Reflect.defineProperty(a,0,{configurable:true}),true);});"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayUpdate.Controls

#print axioms JsProof.Test262.TypedArrayUpdate.Controls.flags_locked
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.flags_locked_write
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.flags_accessor
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.flags_get
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.flags_set
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.flags_partial
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.flags_reflect
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.flags_mismatch
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.flags_natural
