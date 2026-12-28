import Test262KeyIteration
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.KeyIteration.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := KeyIteration.lexAll s | none
  let c ← KeyIteration.parse ts
  return KeyIteration.check c

theorem temporary_sparse : checked r#"var items=[4,,6,,7];var expected=[];for(var k in items){if(items.hasOwnProperty(k)){expected.push(k);}} var list=Object.keys(items);for(var j in list){assert.sameValue(expected[j],list[j]);}"# = some true := by kernel_rfl
theorem inherited_row : checked r#"var entries=[7];Array.prototype.protoExtra="tail";var list=Object.getOwnPropertyNames(entries);for(var k in list){if(list.hasOwnProperty(k)){assert.notSameValue(list[k],"tail");}}"# = some true := by kernel_rfl
theorem high_accessor : checked r#"var seen=false;var input=[1,,4];Object.defineProperty(input,"7788",{enumerable:true,get:function(){return 8;}});var list=Object.keys(input);for(var key in list){if(list[key]==="7788"){seen=true;break;}} assert(seen);"# = some true := by kernel_rfl
theorem shadow_hidden : checked r#"var base={x:4}; var Box=function(){};Box.prototype=base;var input=new Box();Object.defineProperty(input,"x",{get:function(){return 6;},enumerable:false}); var list=Object.keys(input);for(var key in list){assert.notSameValue(list[key],"x");}"# = some true := by kernel_rfl
theorem include_hidden : checked r#"var seen=false;var input={}; Object.defineProperty(input,"hidden",{get:function(){return 4;},configurable:true});var list=Object.getOwnPropertyNames(input);for(var key in list){if(list[key]==="hidden"){seen=true;break;}} assert(seen);"# = some true := by kernel_rfl
theorem boxed_units : checked r#"var items=new String("pq");var expected=[];for(var k in items){if(items.hasOwnProperty(k)){expected.push(k);}} var list=Object.keys(items);for(var j in list){assert.sameValue(expected[j],list[j]);}"# = some true := by kernel_rfl
theorem fresh_date : checked r#"var items=new Date(0);items.note=8;var expected=[];for(var k in items){if(items.hasOwnProperty(k)){expected.push(k);}} var list=Object.keys(items);for(var j in list){assert.sameValue(expected[j],list[j]);}"# = some true := by kernel_rfl
theorem decimal_items : checked r#"var items=[3,4,5];var list=Object.keys(items);var index=0;for(var k in list){if(list.hasOwnProperty(k)){assert.sameValue(list[k],index.toString());index++;}}"# = some true := by kernel_rfl
theorem fresh_function : checked r#"function marker(){}marker.z=4;var list=Object.keys(marker);assert.sameValue(list.length,1);assert.sameValue(list[0],"z");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.KeyIteration.Ordinary.temporary_sparse
#print axioms JsProof.Test262.KeyIteration.Ordinary.inherited_row
#print axioms JsProof.Test262.KeyIteration.Ordinary.high_accessor
#print axioms JsProof.Test262.KeyIteration.Ordinary.shadow_hidden
#print axioms JsProof.Test262.KeyIteration.Ordinary.include_hidden
#print axioms JsProof.Test262.KeyIteration.Ordinary.boxed_units
#print axioms JsProof.Test262.KeyIteration.Ordinary.fresh_date
#print axioms JsProof.Test262.KeyIteration.Ordinary.decimal_items
#print axioms JsProof.Test262.KeyIteration.Ordinary.fresh_function

end JsProof.Test262.KeyIteration.Ordinary
