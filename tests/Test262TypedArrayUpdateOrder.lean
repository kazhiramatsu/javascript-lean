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

theorem order_bad_self : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const bad={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){a["-0"]=bad;});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem order_no_convert : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const bad={valueOf(){throw new Test262Error();}};assert.sameValue(Reflect.defineProperty(a,2,{value:bad}),false);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem order_wrong : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const bad={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){Reflect.defineProperty(a,2,{value:bad});});},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem order_throw_before : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const bad={valueOf(){throw new Test262Error();}};assert.throws(TypeError,function(){Object.defineProperty(a,2,{value:bad});});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem order_throw_after : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const bad={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){Object.defineProperty(a,0,{value:bad});});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem order_thrown : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));const bad={valueOf(){throw new Test262Error();}};assert.throws(TypeError,function(){Object.defineProperty(a,0,{value:bad});});},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem order_big : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.throws(TypeError,function(){a[8]=1;});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem order_number : checked r#"testWithTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.throws(TypeError,function(){a[0]=2n;});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem order_symbol : checked r#"let k=Symbol()
testWithBigIntTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.throws(TypeError,function(){a[0]=k;});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem order_null : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.throws(TypeError,function(){a[0]=null;});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem order_nan : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.throws(TypeError,function(){a[0]=NaN;});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem order_infinite : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.throws(TypeError,function(){a[0]=-Infinity;});},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem order_undef : checked r#"testWithBigIntTypedArrayConstructors(function(C,make){const a=new C(make(2));assert.throws(TypeError,function(){a[0]=undefined;});},null,null,["immutable"]);"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayUpdate.Controls

#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_bad_self
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_no_convert
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_wrong
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_throw_before
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_throw_after
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_thrown
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_big
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_number
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_symbol
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_null
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_nan
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_infinite
#print axioms JsProof.Test262.TypedArrayUpdate.Controls.order_undef
