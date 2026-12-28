import Test262KeyIteration
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.KeyIteration.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := KeyIteration.lexAll s | none
  let c ← KeyIteration.parse ts
  return KeyIteration.check c

theorem inherited_not_own : checked r#"var entries=[7];Array.prototype.protoExtra="tail";var list=Object.getOwnPropertyNames(entries);for(var k in list){assert.notSameValue(list[k],"tail");}"# = some false := by kernel_rfl
theorem visible_shadow : checked r#"var base={x:4}; var Box=function(){};Box.prototype=base;var input=new Box();Object.defineProperty(input,"x",{get:function(){return 6;},enumerable:true}); var list=Object.keys(input);for(var key in list){assert.notSameValue(list[key],"x");}"# = some false := by kernel_rfl
theorem missing_hidden : checked r#"var seen=false;var input={}; Object.defineProperty(input,"hidden",{get:function(){return 4;},configurable:true});var list=Object.keys(input);for(var key in list){if(list[key]==="hidden"){seen=true;break;}} assert(seen);"# = some false := by kernel_rfl
theorem sparse_index : checked r#"var items=[3,,5];var list=Object.keys(items);var index=0;for(var k in list){if(list.hasOwnProperty(k)){assert.sameValue(list[k],index.toString());index++;}}"# = some false := by kernel_rfl
theorem wrong_counter : checked r#"var items=[3,4,5];var list=Object.keys(items);var index=3;for(var k in list){if(list.hasOwnProperty(k)){assert.sameValue(list[k],index.toString());index++;}}"# = some false := by kernel_rfl
theorem wrong_function : checked r#"function marker(){}marker.z=4;var list=Object.keys(marker);assert.sameValue(list.length,2);assert.sameValue(list[0],"z");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.KeyIteration.Wrong.inherited_not_own
#print axioms JsProof.Test262.KeyIteration.Wrong.visible_shadow
#print axioms JsProof.Test262.KeyIteration.Wrong.missing_hidden
#print axioms JsProof.Test262.KeyIteration.Wrong.sparse_index
#print axioms JsProof.Test262.KeyIteration.Wrong.wrong_counter
#print axioms JsProof.Test262.KeyIteration.Wrong.wrong_function

end JsProof.Test262.KeyIteration.Wrong
