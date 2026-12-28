import Test262PrototypeObservation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeObservation.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeObservation.parse ts
  return PrototypeObservation.check m helper p

theorem listed : checked .both false r#"Object.defineProperty(RegExp.prototype,'item',{value:1,enumerable:true}); var sample=new RegExp(); var verifyEnumerable=false; for(var id in sample){if(id==='item'){verifyEnumerable=true;}} assert(verifyEnumerable); assert(!sample.hasOwnProperty('item'));"# = some true := by kernel_rfl
theorem hidden : checked .both false r#"var text='alpha'; Object.defineProperty(Object.prototype,'item',{get:function(){return text;}}); var flag=false; for(var k in Math){if(k==='item'){flag=true;}} assert.sameValue(flag,false); assert.sameValue(Math.item,'alpha');"# = some true := by kernel_rfl
theorem bound_write : checked .both false r#"var f=function(){}; var state=7; Object.defineProperty(Function.prototype,'item',{get:function(){return state;},set:function(v){state=v;}}); var g=f.bind({}); g.item=8; assert.sameValue(f.item,8); assert(!g.hasOwnProperty('item'));"# = some true := by kernel_rfl
theorem own : checked .both false r#"var f=function(){}; Object.defineProperty(Function.prototype,'item',{value:9,writable:true}); var g=f.bind({}); g.item=5; assert(g.hasOwnProperty('item')); assert.sameValue(f.item,9);"# = some true := by kernel_rfl
theorem instance_field : checked .both false r#"Object.defineProperty(Boolean.prototype,'item',{value:false}); var b=new Boolean(true); assert(!b.hasOwnProperty('item')); assert.sameValue(b.item,false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeObservation.Ordinary.listed
#print axioms JsProof.Test262.PrototypeObservation.Ordinary.hidden
#print axioms JsProof.Test262.PrototypeObservation.Ordinary.bound_write
#print axioms JsProof.Test262.PrototypeObservation.Ordinary.own
#print axioms JsProof.Test262.PrototypeObservation.Ordinary.instance_field
end JsProof.Test262.PrototypeObservation.Ordinary
