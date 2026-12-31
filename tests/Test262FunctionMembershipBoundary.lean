import Test262FunctionMembership
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionMembership.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionMembership.lexAll s | return false
  return (FunctionMembership.parse ts).isSome

theorem excluded_duplicate : admitted r#"let passed=true;let obj={foo:false};let C=function(){};Object.defineProperty(C, Symbol.hasInstance,{value:function(inst){passed=inst.foo;return true;}});assert.sameValue(obj instanceof C,true);assert.sameValue(passed,false);let passed=true;let obj={foo:false};let C=function(){};Object.defineProperty(C, Symbol.hasInstance,{value:function(inst){passed=inst.foo;return true;}});assert.sameValue(obj instanceof C,true);assert.sameValue(passed,false);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"let passed=true;let obj={foo:false};let Symbol=function(){};Object.defineProperty(C, Symbol.hasInstance,{value:function(inst){passed=inst.foo;return true;}});assert.sameValue(obj instanceof C,true);assert.sameValue(passed,false);"# = false := by kernel_rfl
theorem excluded_mutate : admitted r#"let passed=true;let obj={foo:false};let C=function(){};Object.defineProperty(C, Symbol.hasInstance,{value:function(inst){passed=inst.bad;return true;}});assert.sameValue(obj instanceof C,true);assert.sameValue(passed,false);"# = false := by kernel_rfl
theorem excluded_non_array : admitted r#"const nonCallables = [{},"other",false,]
for(let nonCallable of nonCallables){assert.sameValue(nonCallable instanceof Function,false);assert.sameValue(nonCallable instanceof Object,false);}assert.throws(TypeError,()=>{function foo(){};let obj={};foo instanceof obj;});let o={[Symbol.hasInstance](v){return false;}}
assert.sameValue(null instanceof o,false);for(let nonCallable of nonCallables){assert.sameValue(Function.prototype[Symbol.hasInstance].call(nonCallable,Object), false);}"# = false := by kernel_rfl
theorem excluded_return_line : admitted r#"assert.throws(TypeError,()=>{var fun=function(){}
var p=new Proxy(fun,{get(target,key){return/*
*/ /not-callable/;}});fun instanceof p;});"# = false := by kernel_rfl
theorem excluded_template : admitted r#"assert.throws(TypeError,()=>{var fun=function(){}
var p=new Proxy(fun,{get(target,key){return /not-callables/;}});fun instanceof p;});"# = false := by kernel_rfl
theorem excluded_syntax : admitted r#"assert.throws(TypeError,()
=>{var fun=function(){}
var p=new Proxy(fun,{get(target,key){return /not-callable/;}});fun instanceof p;});"# = false := by kernel_rfl
theorem excluded_bind_target : admitted r#"let bindme={x:function(){}};let instance=new bindme.x();let xOuter=bindme.x;let bound=xOuter.bind(bindme);let doubleBound=bound.bind(bindme);let tripleBound=doubleBound.bind(bindme);assert.sameValue(Function.prototype[Symbol.hasInstance].call(bound,instance), true);assert.sameValue(Function.prototype[Symbol.hasInstance].call(doubleBound,instance), true);assert.sameValue(Function.prototype[Symbol.hasInstance].call(tripleBound,instance), true);"# = false := by kernel_rfl
theorem excluded_wrong_alias : admitted r#"{function zzzz(){};let xxxx = new Function(); assert.sameValue(xxxx instanceof zzzz,true);assert.sameValue(zzzz[Symbol.hasInstance](xxxx),true);}"# = false := by kernel_rfl
theorem excluded_marker : admitted r#"assert.throws(TypeError,()=>{var fun=function(){}
var p=new Proxy(fun,{get(target,key){return '#regexp';}});fun instanceof p;});"# = false := by kernel_rfl
theorem excluded_skipped : admitted r#"assert.sameValue(Function.prototype[Symbol.hasInstance].call(Object,Object), true);Object();"# = false := by kernel_rfl
theorem excluded_empty : admitted r#" "# = false := by kernel_rfl
theorem excluded_repeat : admitted r#"let desc=Object.getOwnPropertyDescriptor(Function.prototype,Symbol.hasInstance);assert.sameValue(desc.configurable,false);let desc=Object.getOwnPropertyDescriptor(Function.prototype,Symbol.hasInstance);assert.sameValue(desc.configurable,false);"# = false := by kernel_rfl
theorem excluded_mislabeled : admitted r#"assert.sameValue(Function.prototype[Symbol.hasInstance].call(Array,Array), false)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(Function,()=>2), true)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(Object,({})), true)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(Function,null), false)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(Object,Function), true)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(Object,undefined), false)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(Function, Array), true)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(), false)
assert.sameValue(Function.prototype[Symbol.hasInstance].call(({})), false)"# = false := by kernel_rfl
theorem excluded_asi : admitted r#"assert.throws(TypeError,()=>{var fun=function(){}var p=new Proxy(fun,{get(target,key){return /not-callable/;}});fun instanceof p;});"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_duplicate
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_mutate
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_non_array
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_return_line
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_template
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_syntax
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_bind_target
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_wrong_alias
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_marker
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_skipped
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_empty
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_repeat
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_mislabeled
#print axioms JsProof.Test262.FunctionMembership.Boundary.excluded_asi

end JsProof.Test262.FunctionMembership.Boundary
