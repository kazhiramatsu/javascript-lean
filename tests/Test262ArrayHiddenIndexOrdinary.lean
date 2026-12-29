import Test262ArrayHiddenIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayHiddenIndex.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArrayHiddenIndex.lexAll s | none
  let c ← ArrayHiddenIndex.parse ts
  return ArrayHiddenIndex.check c

theorem hidden_slot : checked r#"var list = []; Object.defineProperties(list, {'4': { set: function(){}, get: function(){}, configurable: false }}); for(var item in list) { assert.sameValue(item === '4' && list.hasOwnProperty('4'), false, 'Unexpected key'); }"# = some true := by kernel_rfl
theorem visible_other : checked r#"var list = []; Object.defineProperties(list, {'1': { set: function(){}, get: function(){}, configurable: false, enumerable: true }}); for(var item in list) { assert.sameValue(item === '0' && list.hasOwnProperty('0'), false, 'Unexpected key'); }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArrayHiddenIndex.Ordinary.hidden_slot
#print axioms JsProof.Test262.ArrayHiddenIndex.Ordinary.visible_other

end JsProof.Test262.ArrayHiddenIndex.Ordinary
