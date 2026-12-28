import Test262ApplyEffects
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ApplyEffects.Boundary

private def admitted (s : String) : Bool :=
  match ApplyEffects.lexAll s with
  | .error _ => false
  | .ok ts => (ApplyEffects.parse ts).isSome

theorem no_throw_line : admitted r#"var arrayLike={get length(){throw
new Test262Error();}}; assert.throws(Test262Error,function(){ (function(){}).apply(null,arrayLike); });"# = false := by kernel_rfl
theorem no_arrow_line : admitted r#"let count=0;function fn(){count++;}assert.throws(TypeError,()
=>{Reflect.apply(fn,null,null);});assert.throws(TypeError,()=>{Reflect.apply(fn,null,Symbol());});assert.sameValue(count,0);"# = false := by kernel_rfl
theorem no_return_line : admitted r#"var o={};function fn(){return
o;}var result=Reflect.apply(fn,false,[2,]);assert.sameValue(result,o);"# = false := by kernel_rfl
theorem no_increment_line : admitted r#"let count=0;function fn(){count
++;}assert.throws(TypeError,()=>{Reflect.apply(fn,null,null);});assert.throws(TypeError,()=>{Reflect.apply(fn,null,Symbol());});assert.sameValue(count,0);"# = false := by kernel_rfl
theorem no_leading_zero : admitted r#"var arrayLike={length:04,get 3(){throw new Test262Error();}}; assert.throws(Test262Error,function(){ (function(){}).apply(null,arrayLike); });"# = false := by kernel_rfl
theorem no_writable_descriptor : admitted r#"let count=0;function fn(...args){count++; return args;} let object=new Function();Object.defineProperty(object,"length",{writable:true,get(){return 1;}});assert.compareArray(Reflect.apply(fn,null,object),[undefined]);assert.sameValue(count,1);"# = false := by kernel_rfl
theorem no_rest_comment : admitted r#"let count=0;function fn(./*gap*/..args){count++; return args;} let object=new Function();Object.defineProperty(object,"length",{get(){return 0;}});assert.compareArray(Reflect.apply(fn,null,object),[]);assert.sameValue(count,1);"# = false := by kernel_rfl
theorem no_shadow : admitted r#"var Reflect={};function fn(){return o;}var result=Reflect.apply(fn,false,[2,]);assert.sameValue(result,o);"# = false := by kernel_rfl
theorem no_extra_call : admitted r#"var o={};function fn(){return o;}var result=Reflect.apply(fn,false,[2,]);assert.sameValue(result,o);fn();"# = false := by kernel_rfl
theorem no_rebound : admitted r#"var o={}; var count=0; var results,args; function fn(){count++;results={thisArg:o,args:arguments};} Reflect.apply(fn,o,[,11,,null,]); assert.sameValue(count,1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.ApplyEffects.Boundary.no_throw_line
#print axioms JsProof.Test262.ApplyEffects.Boundary.no_arrow_line
#print axioms JsProof.Test262.ApplyEffects.Boundary.no_return_line
#print axioms JsProof.Test262.ApplyEffects.Boundary.no_increment_line
#print axioms JsProof.Test262.ApplyEffects.Boundary.no_leading_zero
#print axioms JsProof.Test262.ApplyEffects.Boundary.no_writable_descriptor
#print axioms JsProof.Test262.ApplyEffects.Boundary.no_rest_comment
#print axioms JsProof.Test262.ApplyEffects.Boundary.no_shadow
#print axioms JsProof.Test262.ApplyEffects.Boundary.no_extra_call
#print axioms JsProof.Test262.ApplyEffects.Boundary.no_rebound

end JsProof.Test262.ApplyEffects.Boundary
