import Test262ArrayShadow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayShadow.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArrayShadow.lexAll s | none
  let c ← ArrayShadow.parse ts
  return ArrayShadow.check c

theorem partial_shrink : checked r#"var row=[8,9,10,11];Array.prototype[3]=30;Object.defineProperty(row,1,{configurable:false});assert.throws(TypeError,function(){Object.defineProperties(row,{length:{value:0,writable:false}});Array.prototype[3]=40;});assert.sameValue(row.length,2); assert.sameValue(row.hasOwnProperty(3),false); assert.sameValue(row[3],30);"# = some true := by kernel_rfl
theorem shadow_literal : checked r#"Object.defineProperty(Array.prototype,"2",{get:function(){return 13;},configurable:true});var row=[6,,4];assert.sameValue(row[2],4);Object.defineProperty(row,"length",{value:1});assert.sameValue(row[2],13);"# = some true := by kernel_rfl
theorem callback_frame : checked r#"var list=[];Object.preventExtensions(list);assert.throws(TypeError,function(){var attrs={value:"z"}; Object.defineProperty(list,2,attrs);});assert.sameValue(list.hasOwnProperty(2),false);"# = some true := by kernel_rfl
theorem ordered_own : checked r#"var row=[];Object.defineProperty(row,3,{value:8});assert.throws(TypeError,function(){Object.defineProperties(row,{"3":{value:7},"1":{value:4}});});assert(row.hasOwnProperty(1));assert.sameValue(row[1],4);assert.sameValue(row[3],8);"# = some true := by kernel_rfl
theorem collect_first : checked r#"var row=[];assert.throws(TypeError,function(){Object.defineProperties(row,{1:{value:5},2:{get:1}});});assert.sameValue(row.length,0);"# = some true := by kernel_rfl
theorem local_array : checked r#"assert.throws(TypeError,function(){var row=[];Object.defineProperty(row,2,{get:function(){}});Object.defineProperty(row,2,{configurable:true});});"# = some true := by kernel_rfl
theorem type_observation : checked r#"var row=[];Object.defineProperties(row,{4:{enumerable:true}});assert(row.hasOwnProperty("4"));assert.sameValue(typeof row[4],"undefined");"# = some true := by kernel_rfl
theorem locked_length : checked r#"var row=[1,2];Object.defineProperty(row,"length",{writable:false});Object.defineProperty(row,0,{value:"old"});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArrayShadow.Ordinary.partial_shrink
#print axioms JsProof.Test262.ArrayShadow.Ordinary.shadow_literal
#print axioms JsProof.Test262.ArrayShadow.Ordinary.callback_frame
#print axioms JsProof.Test262.ArrayShadow.Ordinary.ordered_own
#print axioms JsProof.Test262.ArrayShadow.Ordinary.collect_first
#print axioms JsProof.Test262.ArrayShadow.Ordinary.local_array
#print axioms JsProof.Test262.ArrayShadow.Ordinary.type_observation
#print axioms JsProof.Test262.ArrayShadow.Ordinary.locked_length

end JsProof.Test262.ArrayShadow.Ordinary
