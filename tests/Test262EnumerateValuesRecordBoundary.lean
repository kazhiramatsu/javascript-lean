import Test262EnumerateValuesRecord
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateValuesRecord.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EnumerateValuesRecord.lexAll s | return false
  return (EnumerateValuesRecord.parse ts).isSome

theorem excluded_wrong_object : admitted r#"var box=new Proxy({},{});Object.defineProperty(box,'first',{configurable:true,enumerable:true,get:function(){}});other.later=false;Object.defineProperty(box,'first',{value:4});assert.compareArray(Object.values(box),[4,false]);"# = false := by kernel_rfl
theorem excluded_handler : admitted r#"var x=new Proxy({},{ownKeys:function(){return [];}});Object.defineProperty(x,'saved',{configurable:true,value:'old'});Object.defineProperty(x,'saved',{enumerable:true,get:function(){return 'new';}});assert.compareArray(Object.values(x),['new']);"# = false := by kernel_rfl
theorem excluded_unmodeled : admitted r#"var map={};Object.defineProperty(map,'head',{enumerable:true,get:function(){return map.name;},});map.name='second';assert.compareArray(Object.values(map),['v','second']);"# = false := by kernel_rfl
theorem excluded_proto : admitted r#"var map={};Object.defineProperty(map,'head',{enumerable:true,get:function(){return 'v';},});map.__proto__='second';assert.compareArray(Object.values(map),['v','second']);"# = false := by kernel_rfl
theorem excluded_cast : admitted r#"var box=new Proxy({},{});Object.defineProperty(box,'first',{configurable:true,enumerable:true,get:function(){}});box.later=false;Object.defineProperty(box,'first',{value:4});assert.compareArray(Object.keys(box),[4,false]);"# = false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateValuesRecord.Boundary.excluded_wrong_object
#print axioms JsProof.Test262.EnumerateValuesRecord.Boundary.excluded_handler
#print axioms JsProof.Test262.EnumerateValuesRecord.Boundary.excluded_unmodeled
#print axioms JsProof.Test262.EnumerateValuesRecord.Boundary.excluded_proto
#print axioms JsProof.Test262.EnumerateValuesRecord.Boundary.excluded_cast

end JsProof.Test262.EnumerateValuesRecord.Boundary
