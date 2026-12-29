import Test262HTMLDDAReflect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAReflect.Ordinary

private def checked := HTMLDDAReflect.inspect

theorem fresh_view : checked .attributes r#"obj={};var attributes={configurable:"",enumerable:2,value:4};proxy=new Proxy(obj,{defineProperty(t,id,desc){assert.sameValue(desc!==attributes,true);assert.sameValue(desc.configurable,false);assert.sameValue(desc.enumerable,true);assert.sameValue(desc.value,4);assert.sameValue("writable" in desc,false);return 0;}});assert.sameValue(Reflect.defineProperty(proxy,"prop",attributes),false);"# = some true := by kernel_rfl
theorem user_truth : checked .results r#"var falseValues=[$262.IsHTMLDDA,null];var value;proxy=new Proxy({},{defineProperty(t,id,desc){return value;}});for(value of falseValues){assert.sameValue(Reflect.defineProperty(proxy,"prop",{value:4}),false);}"# = some true := by kernel_rfl
theorem retained : checked .write r#"obj={};var proxy=new Proxy(obj,{defineProperty(t,id,desc){t[id]=4;return false;}});assert.sameValue(Reflect.defineProperty(proxy,"prop",{value:9}),false);assert.sameValue(obj.prop,4);assert.sameValue(delete obj.prop,true);assert.sameValue("prop" in obj,false);"# = some true := by kernel_rfl
theorem shortened : checked .resize r#"obj=[6,7,8];assert.sameValue(Reflect.defineProperty(obj,"length",{value:2}),true);assert.deepEqual(obj,[6,7]);"# = some true := by kernel_rfl
theorem two_keys : checked .data r#"var obj={};assert.sameValue(Reflect.defineProperty(obj,"x",{value:3}),true);assert.sameValue(obj.x,3);var desc=Reflect.getOwnPropertyDescriptor(obj,"x");assert.deepEqual(desc,{value:3,writable:false,enumerable:false,configurable:false});var key=Symbol("token");assert.sameValue(Reflect.defineProperty(obj,key,{value:9}),true);assert.sameValue(obj[key],9);"# = some true := by kernel_rfl
theorem locked_report : checked .claim r#"obj=Object.freeze({x:10});proxy=new Proxy(obj,{defineProperty(t,id,desc){return 2;}});assert.throws(TypeError,()=>Reflect.defineProperty(proxy,"x",{value:9}));assert.throws(TypeError,()=>Reflect.defineProperty(proxy,"y",{value:7}));assert.sameValue(Reflect.defineProperty(proxy,"x",{value:10}),true);"# = some true := by kernel_rfl
theorem signed_guard : checked .numeric r#"obj=Object.freeze({prop:-0});assert.sameValue(Reflect.defineProperty(obj,"prop",{value:+0}),false);assert.sameValue(Reflect.defineProperty(obj,"prop",{value:-0}),true);"# = some true := by kernel_rfl
theorem nonconfigurable : checked .configure r#"obj=Object.freeze({prop:13});assert.sameValue(Reflect.defineProperty(obj,"prop",{configurable:false}),true);"# = some true := by kernel_rfl
theorem accessor_id : checked .functions r#"function g(){}function s(x){}obj={};Object.defineProperty(obj,"prop",{get:g,set:s,configurable:false});assert.sameValue(Reflect.defineProperty(obj,"prop",{get:g}),true);assert.sameValue(Reflect.defineProperty(obj,"prop",{get:s}),false);assert.sameValue(Reflect.defineProperty(obj,"prop",{set:s}),true);assert.sameValue(Reflect.defineProperty(obj,"prop",{set:g}),false);"# = some true := by kernel_rfl
theorem first_throw : checked .coercion r#"var poison=(counter=>new Proxy({},new Proxy({},{get(){throw counter++;}})))(11);assertThrowsValue(()=>{Reflect.defineProperty(poison,{toString(){throw 14;},valueOf(){throw 15;}},poison);},14);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAReflect.Ordinary.fresh_view
#print axioms JsProof.Test262.HTMLDDAReflect.Ordinary.user_truth
#print axioms JsProof.Test262.HTMLDDAReflect.Ordinary.retained
#print axioms JsProof.Test262.HTMLDDAReflect.Ordinary.shortened
#print axioms JsProof.Test262.HTMLDDAReflect.Ordinary.two_keys
#print axioms JsProof.Test262.HTMLDDAReflect.Ordinary.locked_report
#print axioms JsProof.Test262.HTMLDDAReflect.Ordinary.signed_guard
#print axioms JsProof.Test262.HTMLDDAReflect.Ordinary.nonconfigurable
#print axioms JsProof.Test262.HTMLDDAReflect.Ordinary.accessor_id
#print axioms JsProof.Test262.HTMLDDAReflect.Ordinary.first_throw

end JsProof.Test262.HTMLDDAReflect.Ordinary
