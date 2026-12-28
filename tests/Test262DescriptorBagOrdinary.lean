import Test262DescriptorBag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorBag.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorBag.lexAll s | none
  let c ← DescriptorBag.parse ts
  return DescriptorBag.check c

theorem array_effect : checked r#"var targetObj={};var box=[];var seen=false;Object.defineProperty(box,"packed",{get:function(){seen=this instanceof Array;return {value:7};},enumerable:true});Object.defineProperties(targetObj,box);assert(seen);assert.sameValue(targetObj.packed,7);"# = some true := by kernel_rfl
theorem hidden_input : checked r#"var output={};var source={};var readIt=false;Object.defineProperty(source,"secret",{get:function(){readIt=this instanceof Object;return 3;},enumerable:false});Object.defineProperties(output,source);assert.sameValue(readIt,false);assert.sameValue(output.hasOwnProperty("secret"),false);"# = some true := by kernel_rfl
theorem prototype_effect : checked r#"var resultObj={};var parentObj={};var called=false;Object.defineProperty(parentObj,"key",{get:function(){called=this instanceof Object;return 0;},enumerable:true});var Make=function(){};Make.prototype=parentObj;var link=new Make();Object.defineProperty(link,"key",{get:function(){return {set:function(){}};},enumerable:true});Object.defineProperties(resultObj,link);assert.sameValue(called,false);assert(resultObj.hasOwnProperty("key"));assert.sameValue(typeof resultObj.key,"undefined");"# = some true := by kernel_rfl
theorem same_space : checked r#"var reportObj={};var seen=false;Object.defineProperty(JSON,"counted",{get:function(){seen=(this===JSON);return {};},enumerable:true,configurable:true});Object.defineProperties(reportObj,JSON);assert(seen);assert(reportObj.hasOwnProperty("counted"));"# = some true := by kernel_rfl
theorem counter_order : checked r#"var out={};var m=new RegExp();var flag=false;Object.defineProperty(m,"early",{get:function(){flag=this instanceof Date;return {};},enumerable:true});Object.defineProperty(m,"late",{get:function(){flag=this instanceof RegExp;return {};},enumerable:true});Object.defineProperties(out,m);assert(flag);"# = some true := by kernel_rfl
theorem math_assign : checked r#"var reportObj={};Math.answer={value:42};Object.defineProperties(reportObj,Math);assert.sameValue(reportObj.answer,42);"# = some true := by kernel_rfl
theorem empty_box : checked r#"var destination={};var provider=new String();var readIt=false;Object.defineProperty(provider,"topic",{get:function(){readIt=this instanceof String;return {};},enumerable:true});Object.defineProperties(destination,provider);assert(readIt);assert.sameValue(destination.hasOwnProperty("length"),false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorBag.Ordinary.array_effect
#print axioms JsProof.Test262.DescriptorBag.Ordinary.hidden_input
#print axioms JsProof.Test262.DescriptorBag.Ordinary.prototype_effect
#print axioms JsProof.Test262.DescriptorBag.Ordinary.same_space
#print axioms JsProof.Test262.DescriptorBag.Ordinary.counter_order
#print axioms JsProof.Test262.DescriptorBag.Ordinary.math_assign
#print axioms JsProof.Test262.DescriptorBag.Ordinary.empty_box

end JsProof.Test262.DescriptorBag.Ordinary
