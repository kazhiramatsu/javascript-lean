import Test262DescriptorBag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorBag.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorBag.lexAll s | none
  let c ← DescriptorBag.parse ts
  return DescriptorBag.check c

theorem other_space : checked r#"var reportObj={};var seen=false;Object.defineProperty(Math,"counted",{get:function(){seen=(this===JSON);return {};},enumerable:true});Object.defineProperties(reportObj,Math);assert(seen);"# = some false := by kernel_rfl
theorem wrong_order : checked r#"var out={};var box=new Number(4);var flag=false;Object.defineProperty(box,"early",{get:function(){flag=this instanceof Number;return {};},enumerable:true});Object.defineProperty(box,"late",{get:function(){flag=this instanceof Date;return {};},enumerable:true});Object.defineProperties(out,box);assert(flag);"# = some false := by kernel_rfl
theorem inherited_item : checked r#"var out={};var source={};Object.defineProperty(source,"k",{value:{value:5},enumerable:true});var Maker=function(){};Maker.prototype=source;var child=new Maker();Object.defineProperties(out,child);assert(out.hasOwnProperty("k"));"# = some false := by kernel_rfl
theorem hidden_read : checked r#"var sink={};var input={};var readIt=false;Object.defineProperty(input,"hidden",{get:function(){readIt=this instanceof Object;return {};},enumerable:false});Object.defineProperties(sink,input);assert(readIt);"# = some false := by kernel_rfl
theorem shadowed_read : checked r#"var sink={};var input={};Object.defineProperty(input,"p",{get:function(){return {value:9};},enumerable:true});var Maker=function(){};Maker.prototype=input;var link=new Maker();Object.defineProperty(link,"p",{value:{value:10},enumerable:true});Object.defineProperties(sink,link);assert.sameValue(sink.p,9);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorBag.Wrong.other_space
#print axioms JsProof.Test262.DescriptorBag.Wrong.wrong_order
#print axioms JsProof.Test262.DescriptorBag.Wrong.inherited_item
#print axioms JsProof.Test262.DescriptorBag.Wrong.hidden_read
#print axioms JsProof.Test262.DescriptorBag.Wrong.shadowed_read

end JsProof.Test262.DescriptorBag.Wrong
