import Test262FunctionMembership
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionMembership.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionMembership.lexAll s | none
  let c ← FunctionMembership.parse ts
  return FunctionMembership.check c

theorem case_unchanged : checked r#"let passed=true;let obj={foo:false};let C=function(){};Object.defineProperty(C, Symbol.hasInstance,{value:function(inst){passed=inst.foo;return true;}});assert.sameValue(obj instanceof C,true);assert.sameValue(passed,true);"# = some false := by kernel_rfl
theorem case_expected_true : checked r#"{let obj={[Symbol.hasInstance](v){return false;}};let whatevs={};assert.sameValue(whatevs instanceof obj,true);}"# = some false := by kernel_rfl
theorem case_wrong_class : checked r#"assert.throws(SyntaxError,()=>{var fun=function(){}
var p=new Proxy(fun,{get(target,key){return /not-callable/;}});fun instanceof p;});"# = some false := by kernel_rfl
theorem case_arr : checked r#"assert.sameValue(Function.prototype[Symbol.hasInstance].call(Array,Function), true);"# = some false := by kernel_rfl
theorem case_bound_false : checked r#"let bindme={x:function(){}};let instance=new bindme.x();let xOuter=bindme.x;let bound=xOuter.bind(bindme);let doubleBound=bound.bind(bindme);let tripleBound=bound.bind(doubleBound);assert.sameValue(Function.prototype[Symbol.hasInstance].call(bound,instance), false);assert.sameValue(Function.prototype[Symbol.hasInstance].call(doubleBound,instance), true);assert.sameValue(Function.prototype[Symbol.hasInstance].call(tripleBound,instance), true);"# = some false := by kernel_rfl
theorem case_other : checked r#"let desc=Object.getOwnPropertyDescriptor(Function.prototype,Symbol.hasInstance);assert.sameValue(desc.configurable,true);"# = some false := by kernel_rfl
theorem case_second_loop : checked r#"const nonCallables = [undefined,0,"other",false,]
for(let nonCallable of nonCallables){assert.sameValue(nonCallable instanceof Function,false);assert.sameValue(nonCallable instanceof Object,false);}assert.throws(TypeError,()=>{function foo(){};let obj={};foo instanceof obj;});let o={[Symbol.hasInstance](v){return false;}}
assert.sameValue(null instanceof o,false);for(let nonCallable of nonCallables){assert.sameValue(Function.prototype[Symbol.hasInstance].call(nonCallable,Object), true);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionMembership.Wrong.case_unchanged
#print axioms JsProof.Test262.FunctionMembership.Wrong.case_expected_true
#print axioms JsProof.Test262.FunctionMembership.Wrong.case_wrong_class
#print axioms JsProof.Test262.FunctionMembership.Wrong.case_arr
#print axioms JsProof.Test262.FunctionMembership.Wrong.case_bound_false
#print axioms JsProof.Test262.FunctionMembership.Wrong.case_other
#print axioms JsProof.Test262.FunctionMembership.Wrong.case_second_loop

end JsProof.Test262.FunctionMembership.Wrong
