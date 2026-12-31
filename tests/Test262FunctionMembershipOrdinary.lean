import Test262FunctionMembership
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionMembership.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionMembership.lexAll s | none
  let c ← FunctionMembership.parse ts
  return FunctionMembership.check c

theorem case_trace : checked r#"let passed=true;let obj={foo:false};let C=function(){};Object.defineProperty(C, Symbol.hasInstance,{value:function(inst){passed=inst.foo;return true;}});assert.sameValue(obj instanceof C,true);assert.sameValue(passed,false);"# = some true := by kernel_rfl
theorem case_custom_false : checked r#"{let obj={[Symbol.hasInstance](v){return false;}};let whatevs={};assert.sameValue(whatevs instanceof obj,false);}"# = some true := by kernel_rfl
theorem case_fresh : checked r#"{function zzzz(){};let xxxx = new zzzz(); assert.sameValue(xxxx instanceof zzzz,true);assert.sameValue(zzzz[Symbol.hasInstance](xxxx),true);}"# = some true := by kernel_rfl
theorem case_dense : checked r#"const nonCallables = [undefined,0,"other",false,]
for(let nonCallable of nonCallables){assert.sameValue(nonCallable instanceof Function,false);assert.sameValue(nonCallable instanceof Object,false);}assert.throws(TypeError,()=>{function foo(){};let obj={};foo instanceof obj;});let o={[Symbol.hasInstance](v){return false;}}
assert.sameValue(null instanceof o,false);for(let nonCallable of nonCallables){assert.sameValue(Function.prototype[Symbol.hasInstance].call(nonCallable,Object), false);}"# = some true := by kernel_rfl
theorem case_omitted : checked r#"assert.sameValue(Function.prototype[Symbol.hasInstance].call(Array,Array), false)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(Function,()=>1), true)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(Object,({})), true)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(Function,null), false)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(Object,Function), true)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(Object,undefined), false)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(Function, Array), true)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(), false)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(({})), false)"# = some true := by kernel_rfl
theorem case_receivers : checked r#"let bindme={x:function(){}};let instance=new bindme.x();let xOuter=bindme.x;let bound=xOuter.bind(bindme);let doubleBound=bound.bind(bindme);let tripleBound=bound.bind(doubleBound);assert.sameValue(Function.prototype[Symbol.hasInstance].call(bound,instance), true);assert.sameValue(Function.prototype[Symbol.hasInstance].call(doubleBound,instance), true);assert.sameValue(Function.prototype[Symbol.hasInstance].call(tripleBound,instance), true);"# = some true := by kernel_rfl
theorem case_frozen : checked r#"let desc=Object.getOwnPropertyDescriptor(Function.prototype,Symbol.hasInstance);assert.sameValue(desc.configurable,false);"# = some true := by kernel_rfl
theorem case_nonmethod : checked r#"assert.throws(TypeError,()=>{var fun=function(){}
var p=new Proxy(fun,{get(target,key){return /not-callable/;}});fun instanceof p;});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionMembership.Ordinary.case_trace
#print axioms JsProof.Test262.FunctionMembership.Ordinary.case_custom_false
#print axioms JsProof.Test262.FunctionMembership.Ordinary.case_fresh
#print axioms JsProof.Test262.FunctionMembership.Ordinary.case_dense
#print axioms JsProof.Test262.FunctionMembership.Ordinary.case_omitted
#print axioms JsProof.Test262.FunctionMembership.Ordinary.case_receivers
#print axioms JsProof.Test262.FunctionMembership.Ordinary.case_frozen
#print axioms JsProof.Test262.FunctionMembership.Ordinary.case_nonmethod

end JsProof.Test262.FunctionMembership.Ordinary
