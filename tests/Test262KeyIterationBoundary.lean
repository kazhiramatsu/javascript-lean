import Test262KeyIteration
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.KeyIteration.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := KeyIteration.lexAll s | return false
  return (KeyIteration.parse ts).isSome

theorem excluded_constructor_mix : admitted r#"var base={x:4}; var Box=function(){};Box.prototype=base;var input=new Other();Object.defineProperty(input,"x",{get:function(){return 6;},enumerable:false}); var list=Object.keys(input);for(var key in list){assert.notSameValue(list[key],"x");}"# = false := by kernel_rfl
theorem excluded_getter_effect : admitted r#"var input={}; Object.defineProperty(input,"hidden",{get:function(){run();return 4;},configurable:true});var list=Object.keys(input);for(var key in list){assert.notSameValue(list[key],"x");}"# = false := by kernel_rfl
theorem excluded_getter_gap : admitted r#"var input={}; Object.defineProperty(input,"hidden",{get:function(){return
4;},configurable:true});var list=Object.keys(input);for(var key in list){assert.notSameValue(list[key],"x");}"# = false := by kernel_rfl
theorem excluded_field_collision : admitted r#"var input={}; Object.defineProperty(input,"hidden",{value:4,get:function(){return 4;},configurable:true});var list=Object.keys(input);for(var key in list){assert.notSameValue(list[key],"x");}"# = false := by kernel_rfl
theorem excluded_repeated_field : admitted r#"var input={}; Object.defineProperty(input,"hidden",{configurable:true,get:function(){return 4;},configurable:true});var list=Object.keys(input);for(var key in list){assert.notSameValue(list[key],"x");}"# = false := by kernel_rfl
theorem excluded_temp_alias : admitted r#"var items=[4,,6,,7];var expected=[];for(var k in items){if(items.hasOwnProperty(k)){expected.push(k);}} var list=Object.keys(expected);for(var j in list){assert.sameValue(expected[j],list[j]);}"# = false := by kernel_rfl
theorem excluded_missing_loop : admitted r#"var items=[4,,6,,7];var expected=[];for(var k in items){if(items.hasOwnProperty(k)){expected.push(k);}} var list=Object.keys(items);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var items=[4,,6,,7];var expected=[];for(var k in items){if(items.hasOwnProperty(k)){expected.push(k);}} var list=Object.keys(items);for(var j in list){assert.sameValue(expected[j],list[j]);}host();"# = false := by kernel_rfl
theorem excluded_reserved_name : admitted r#"var Object=[4,,6,,7];var expected=[];for(var k in Object){if(Object.hasOwnProperty(k)){expected.push(k);}} var list=Object.keys(Object);for(var j in list){assert.sameValue(expected[j],list[j]);}"# = false := by kernel_rfl
theorem excluded_wrong_counter : admitted r#"var items=[3,4,5];var list=Object.keys(items);var index=0;for(var k in list){if(list.hasOwnProperty(k)){assert.sameValue(list[k],index.toString());k++;}}"# = false := by kernel_rfl

#print axioms JsProof.Test262.KeyIteration.Boundary.excluded_constructor_mix
#print axioms JsProof.Test262.KeyIteration.Boundary.excluded_getter_effect
#print axioms JsProof.Test262.KeyIteration.Boundary.excluded_getter_gap
#print axioms JsProof.Test262.KeyIteration.Boundary.excluded_field_collision
#print axioms JsProof.Test262.KeyIteration.Boundary.excluded_repeated_field
#print axioms JsProof.Test262.KeyIteration.Boundary.excluded_temp_alias
#print axioms JsProof.Test262.KeyIteration.Boundary.excluded_missing_loop
#print axioms JsProof.Test262.KeyIteration.Boundary.excluded_trailing
#print axioms JsProof.Test262.KeyIteration.Boundary.excluded_reserved_name
#print axioms JsProof.Test262.KeyIteration.Boundary.excluded_wrong_counter

end JsProof.Test262.KeyIteration.Boundary
