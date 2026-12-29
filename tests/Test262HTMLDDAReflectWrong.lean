import Test262HTMLDDAReflect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAReflect.Wrong

private def checked := HTMLDDAReflect.inspect

theorem aliased : checked .attributes r#"obj={};var attributes={configurable:"",enumerable:2,value:4};proxy=new Proxy(obj,{defineProperty(t,id,desc){assert.sameValue(desc!==attributes,false);assert.sameValue(desc.configurable,false);assert.sameValue(desc.enumerable,true);assert.sameValue(desc.value,4);assert.sameValue("writable" in desc,false);return 0;}});assert.sameValue(Reflect.defineProperty(proxy,"prop",attributes),false);"# = some false := by kernel_rfl
theorem changed_target : checked .write r#"obj={};var proxy=new Proxy(obj,{defineProperty(t,id,desc){t[id]=4;return false;}});assert.sameValue(Reflect.defineProperty(proxy,"prop",{value:9}),false);assert.sameValue(obj.prop,9);assert.sameValue(delete obj.prop,true);assert.sameValue("prop" in obj,false);"# = some false := by kernel_rfl
theorem not_callable_test : checked .results r#"var falseValues=[$262.IsHTMLDDA,1];var value;proxy=new Proxy({},{defineProperty(t,id,desc){return value;}});for(value of falseValues){assert.sameValue(Reflect.defineProperty(proxy,"prop",{value:4}),false);}"# = some false := by kernel_rfl
theorem no_claim : checked .claim r#"obj=Object.freeze({x:10});proxy=new Proxy(obj,{defineProperty(t,id,desc){return 0;}});assert.throws(TypeError,()=>Reflect.defineProperty(proxy,"x",{value:9}));assert.throws(TypeError,()=>Reflect.defineProperty(proxy,"y",{value:7}));assert.sameValue(Reflect.defineProperty(proxy,"x",{value:10}),true);"# = some false := by kernel_rfl
theorem same_zero : checked .numeric r#"obj=Object.freeze({prop:0});assert.sameValue(Reflect.defineProperty(obj,"prop",{value:+0}),false);assert.sameValue(Reflect.defineProperty(obj,"prop",{value:-0}),true);"# = some false := by kernel_rfl
theorem value_first : checked .coercion r#"var poison=(counter=>new Proxy({},new Proxy({},{get(){throw counter++;}})))(11);assertThrowsValue(()=>{Reflect.defineProperty(poison,{toString(){throw 14;},valueOf(){throw 15;}},poison);},15);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAReflect.Wrong.aliased
#print axioms JsProof.Test262.HTMLDDAReflect.Wrong.changed_target
#print axioms JsProof.Test262.HTMLDDAReflect.Wrong.not_callable_test
#print axioms JsProof.Test262.HTMLDDAReflect.Wrong.no_claim
#print axioms JsProof.Test262.HTMLDDAReflect.Wrong.same_zero
#print axioms JsProof.Test262.HTMLDDAReflect.Wrong.value_first

end JsProof.Test262.HTMLDDAReflect.Wrong
