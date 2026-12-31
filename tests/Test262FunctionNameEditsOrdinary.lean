import Test262FunctionNameEdits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameEdits.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionNameEdits.lexAll s | none
  let c ← FunctionNameEdits.parse ts
  return FunctionNameEdits.check c

theorem strict_callback : checked r#"function testFunctionName(f){var name=f.name;f.name='early';assert.sameValue(f.name,name);assert.sameValue(delete f.name,true);assert.sameValue(f.name,'');assert.sameValue(f.hasOwnProperty('name'),false);f.name='late';assert.sameValue(f.name,'');Object.defineProperty(f,'name',{value:'edit'});assert.sameValue(f.name,'edit');}function testFunctionNameStrict(f){'use strict';var name=f.name;assert.throws(TypeError,function(){f.name='early';});assert.sameValue(f.name,name);assert.sameValue(delete f.name,true);assert.sameValue(f.name,'');assert.sameValue(f.hasOwnProperty('name'),false);assert.throws(TypeError,function(){f.name='late';});assert.sameValue(f.name,'');Object.defineProperty(f,'name',{value:'edit'});assert.sameValue(f.name,'edit');}function f(){};Object.defineProperty(f,'name',{value:'global'});assert.sameValue(f.name,'global');testFunctionNameStrict(Array.prototype.forEach);"# = some true := by kernel_rfl
theorem non_strict : checked r#"function testFunctionName(f){var name=f.name;f.name='early';assert.sameValue(f.name,name);assert.sameValue(delete f.name,true);assert.sameValue(f.name,'');assert.sameValue(f.hasOwnProperty('name'),false);f.name='late';assert.sameValue(f.name,'');Object.defineProperty(f,'name',{value:'edit'});assert.sameValue(f.name,'edit');}function testFunctionNameStrict(f){'use strict';var name=f.name;assert.throws(TypeError,function(){f.name='early';});assert.sameValue(f.name,name);assert.sameValue(delete f.name,true);assert.sameValue(f.name,'');assert.sameValue(f.hasOwnProperty('name'),false);assert.throws(TypeError,function(){f.name='late';});assert.sameValue(f.name,'');Object.defineProperty(f,'name',{value:'edit'});assert.sameValue(f.name,'edit');}assert.sameValue(Object.getOwnPropertyDescriptor(Object,'name').value,'Object');function f(){};Object.defineProperty(f,'name',{value:'global'});assert.sameValue(f.name,'global');testFunctionName(Function.prototype.call);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameEdits.Ordinary.strict_callback
#print axioms JsProof.Test262.FunctionNameEdits.Ordinary.non_strict

end JsProof.Test262.FunctionNameEdits.Ordinary
