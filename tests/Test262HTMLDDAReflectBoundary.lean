import Test262HTMLDDAReflect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAReflect.Boundary

private def admitted (r : HTMLDDAReflect.Role) (s : String) : Bool := (HTMLDDAReflect.propose r s).isSome

theorem excluded_loose : admitted .attributes r#"obj={};var attributes={configurable:"",enumerable:2,value:4};proxy=new Proxy(obj,{defineProperty(t,id,desc){assert.sameValue(desc!=attributes,true);assert.sameValue(desc.configurable,false);assert.sameValue(desc.enumerable,true);assert.sameValue(desc.value,4);assert.sameValue("writable" in desc,false);return 0;}});assert.sameValue(Reflect.defineProperty(proxy,"prop",attributes),false);"# = false := by kernel_rfl
theorem excluded_split_neq : admitted .attributes r#"obj={};var attributes={configurable:"",enumerable:2,value:4};proxy=new Proxy(obj,{defineProperty(t,id,desc){assert.sameValue(desc! ==attributes,true);assert.sameValue(desc.configurable,false);assert.sameValue(desc.enumerable,true);assert.sameValue(desc.value,4);assert.sameValue("writable" in desc,false);return 0;}});assert.sameValue(Reflect.defineProperty(proxy,"prop",attributes),false);"# = false := by kernel_rfl
theorem excluded_overflow : admitted .resize r#"obj=[6,7,8];assert.sameValue(Reflect.defineProperty(obj,"length",{value:5}),true);assert.deepEqual(obj,[6,7]);"# = false := by kernel_rfl
theorem excluded_method : admitted .write r#"obj={};var proxy=new Proxy(obj,{defineProperty(t,id,desc){obj[id]=4;return false;}});assert.sameValue(Reflect.defineProperty(proxy,"prop",{value:9}),false);assert.sameValue(obj.prop,4);assert.sameValue(delete obj.prop,true);assert.sameValue("prop" in obj,false);"# = false := by kernel_rfl
theorem excluded_prototype_key : admitted .write r#"obj={};var proxy=new Proxy(obj,{defineProperty(t,id,desc){t[id]=4;return false;}});assert.sameValue(Reflect.defineProperty(proxy,"prototype",{value:9}),false);assert.sameValue(obj.prop,4);assert.sameValue(delete obj.prop,true);assert.sameValue("prop" in obj,false);"# = false := by kernel_rfl
theorem excluded_missing_slot : admitted .results r#"var falseValues=[undefined,null];var value;proxy=new Proxy({},{defineProperty(t,id,desc){return value;}});for(value of falseValues){assert.sameValue(Reflect.defineProperty(proxy,"prop",{value:4}),false);}"# = false := by kernel_rfl
theorem excluded_return_line : admitted .claim r#"obj=Object.freeze({x:10});proxy=new Proxy(obj,{defineProperty(t,id,desc){return
2;}});assert.throws(TypeError,()=>Reflect.defineProperty(proxy,"x",{value:9}));assert.throws(TypeError,()=>Reflect.defineProperty(proxy,"y",{value:7}));assert.sameValue(Reflect.defineProperty(proxy,"x",{value:10}),true);"# = false := by kernel_rfl
theorem excluded_poison_line : admitted .coercion r#"var poison=(counter=>new Proxy({},new Proxy({},{get(){throw counter
++;}})))(11);assertThrowsValue(()=>{Reflect.defineProperty(poison,{toString(){throw 14;},valueOf(){throw 15;}},poison);},14);"# = false := by kernel_rfl
theorem excluded_accessor : admitted .functions r#"function g(){}function s(x){}obj={};Object.defineProperty(obj,"prop",{get:s,set:s,configurable:false});assert.sameValue(Reflect.defineProperty(obj,"prop",{get:g}),true);assert.sameValue(Reflect.defineProperty(obj,"prop",{get:s}),false);assert.sameValue(Reflect.defineProperty(obj,"prop",{set:s}),true);assert.sameValue(Reflect.defineProperty(obj,"prop",{set:g}),false);"# = false := by kernel_rfl
theorem excluded_stale : admitted .configure r#"obj=Object.freeze({prop:13});assert.sameValue(Reflect.defineProperty(obj,"prop",{configurable:false}),true);obj=undefined;"# = false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAReflect.Boundary.excluded_loose
#print axioms JsProof.Test262.HTMLDDAReflect.Boundary.excluded_split_neq
#print axioms JsProof.Test262.HTMLDDAReflect.Boundary.excluded_overflow
#print axioms JsProof.Test262.HTMLDDAReflect.Boundary.excluded_method
#print axioms JsProof.Test262.HTMLDDAReflect.Boundary.excluded_prototype_key
#print axioms JsProof.Test262.HTMLDDAReflect.Boundary.excluded_missing_slot
#print axioms JsProof.Test262.HTMLDDAReflect.Boundary.excluded_return_line
#print axioms JsProof.Test262.HTMLDDAReflect.Boundary.excluded_poison_line
#print axioms JsProof.Test262.HTMLDDAReflect.Boundary.excluded_accessor
#print axioms JsProof.Test262.HTMLDDAReflect.Boundary.excluded_stale

end JsProof.Test262.HTMLDDAReflect.Boundary
