import Test262EnumerateValuesRecord
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateValuesRecord.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateValuesRecord.lexAll s | none
  let c ← EnumerateValuesRecord.parse ts
  return EnumerateValuesRecord.check c

theorem converted : checked r#"var box=new Proxy({},{});Object.defineProperty(box,'first',{configurable:true,enumerable:true,get:function(){}});box.later=false;Object.defineProperty(box,'first',{value:4});assert.compareArray(Object.values(box),[4,false]);"# = some true := by kernel_rfl
theorem accessed : checked r#"var map={};Object.defineProperty(map,'head',{enumerable:true,get:function(){return 'v';},});map.name='second';assert.compareArray(Object.values(map),['v','second']);"# = some true := by kernel_rfl
theorem new_accessor : checked r#"var x=new Proxy({},{});Object.defineProperty(x,'saved',{configurable:true,value:'old'});Object.defineProperty(x,'saved',{enumerable:true,get:function(){return 'new';}});assert.compareArray(Object.values(x),['new']);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EnumerateValuesRecord.Ordinary.converted
#print axioms JsProof.Test262.EnumerateValuesRecord.Ordinary.accessed
#print axioms JsProof.Test262.EnumerateValuesRecord.Ordinary.new_accessor

end JsProof.Test262.EnumerateValuesRecord.Ordinary
