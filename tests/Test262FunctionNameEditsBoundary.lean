import Test262FunctionNameEdits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameEdits.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionNameEdits.lexAll s | return false
  return (FunctionNameEdits.parse ts).isSome

theorem excluded_escaped : admitted r#"function testFunctionName(f){var name=f.name;f.name='early';assert.sameValue(f.name,name);assert.sameValue(delete f.name,true);assert.sameValue(f.name,'');assert.sameValue(f.hasOwnProperty('name'),false);f.name='late';assert.sameValue(f.name,'');Object.defineProperty(f,'name',{value:'edit'});assert.sameValue(f.name,'edit');}function testFunctionNameStrict(f){'use\x20strict';var name=f.name;assert.throws(TypeError,function(){f.name='early';});assert.sameValue(f.name,name);assert.sameValue(delete f.name,true);assert.sameValue(f.name,'');assert.sameValue(f.hasOwnProperty('name'),false);assert.throws(TypeError,function(){f.name='late';});assert.sameValue(f.name,'');Object.defineProperty(f,'name',{value:'edit'});assert.sameValue(f.name,'edit');}function f(){};Object.defineProperty(f,'name',{value:'global'});assert.sameValue(f.name,'global');testFunctionNameStrict(Array.prototype.forEach);"# = false := by kernel_rfl
theorem excluded_omitted : admitted r#"function testFunctionName(f){var name=f.name;f.name='early';assert.sameValue(f.name,name);assert.sameValue(delete f.name,true);assert.sameValue(f.name,'');assert.sameValue(f.hasOwnProperty('name'),false);f.name='late';assert.sameValue(f.name,'');Object.defineProperty(f,'name',{value:'edit'});assert.sameValue(f.name,'edit');}function testFunctionNameStrict(f){var name=f.name;assert.throws(TypeError,function(){f.name='early';});assert.sameValue(f.name,name);assert.sameValue(delete f.name,true);assert.sameValue(f.name,'');assert.sameValue(f.hasOwnProperty('name'),false);assert.throws(TypeError,function(){f.name='late';});assert.sameValue(f.name,'');Object.defineProperty(f,'name',{value:'edit'});assert.sameValue(f.name,'edit');}function f(){};Object.defineProperty(f,'name',{value:'global'});assert.sameValue(f.name,'global');testFunctionNameStrict(Array.prototype.forEach);"# = false := by kernel_rfl
theorem excluded_wrong_error : admitted r#"function testFunctionName(f){var name=f.name;f.name='early';assert.sameValue(f.name,name);assert.sameValue(delete f.name,true);assert.sameValue(f.name,'');assert.sameValue(f.hasOwnProperty('name'),false);f.name='late';assert.sameValue(f.name,'');Object.defineProperty(f,'name',{value:'edit'});assert.sameValue(f.name,'edit');}function testFunctionNameStrict(f){'use strict';var name=f.name;assert.throws(ReferenceError,function(){f.name='early';});assert.sameValue(f.name,name);assert.sameValue(delete f.name,true);assert.sameValue(f.name,'');assert.sameValue(f.hasOwnProperty('name'),false);assert.throws(TypeError,function(){f.name='late';});assert.sameValue(f.name,'');Object.defineProperty(f,'name',{value:'edit'});assert.sameValue(f.name,'edit');}function f(){};Object.defineProperty(f,'name',{value:'global'});assert.sameValue(f.name,'global');testFunctionNameStrict(Array.prototype.forEach);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"function testFunctionName(f){var name=f.name;f.name='early';assert.sameValue(f.name,name);assert.sameValue(delete f.name,true);assert.sameValue(f.name,'');assert.sameValue(f.hasOwnProperty('name'),false);f.name='late';assert.sameValue(f.name,'');Object.defineProperty(f,'name',{value:'edit'});assert.sameValue(f.name,'edit');}function testFunctionNameStrict(f){'use strict';var name=f.name;assert.throws(TypeError,function(){f.name='early';});assert.sameValue(f.name,name);assert.sameValue(delete f.name,true);assert.sameValue(f.name,'');assert.sameValue(f.hasOwnProperty('name'),false);assert.throws(TypeError,function(){f.name='late';});assert.sameValue(f.name,'');Object.defineProperty(f,'name',{value:'edit'});assert.sameValue(f.name,'edit');}function f(){};Object.defineProperty(f,'name',{value:'global'});assert.sameValue(f.name,'global');testFunctionNameStrict(Array.prototype.forEach);var Array;"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameEdits.Boundary.excluded_escaped
#print axioms JsProof.Test262.FunctionNameEdits.Boundary.excluded_omitted
#print axioms JsProof.Test262.FunctionNameEdits.Boundary.excluded_wrong_error
#print axioms JsProof.Test262.FunctionNameEdits.Boundary.excluded_extra

end JsProof.Test262.FunctionNameEdits.Boundary
