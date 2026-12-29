import Test262ArrayHiddenIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayHiddenIndex.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArrayHiddenIndex.lexAll s | return false
  return (ArrayHiddenIndex.parse ts).isSome

theorem excluded_non_index : admitted r#"var list = []; Object.defineProperties(list, {'04': { set: function(){}, get: function(){}, configurable: false }}); for(var item in list) { assert.sameValue(item === '04' && list.hasOwnProperty('04'), false, 'Unexpected key'); }"# = false := by kernel_rfl
theorem excluded_different : admitted r#"var list = []; Object.defineProperties(list, {'4': { set: function(){}, get: function(){}, configurable: false }}); for(var item in list) { assert.sameValue(item === '4' && list.hasOwnProperty('2'), false, 'Unexpected key'); }"# = false := by kernel_rfl
theorem excluded_getter_body : admitted r#"var list = []; Object.defineProperties(list, {'4': { set: function(){}, get: function(){ throw 1; }, configurable: false }}); for(var item in list) { assert.sameValue(item === '4' && list.hasOwnProperty('4'), false, 'Unexpected key'); }"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArrayHiddenIndex.Boundary.excluded_non_index
#print axioms JsProof.Test262.ArrayHiddenIndex.Boundary.excluded_different
#print axioms JsProof.Test262.ArrayHiddenIndex.Boundary.excluded_getter_body

end JsProof.Test262.ArrayHiddenIndex.Boundary
