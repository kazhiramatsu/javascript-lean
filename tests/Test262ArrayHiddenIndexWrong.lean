import Test262ArrayHiddenIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayHiddenIndex.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArrayHiddenIndex.lexAll s | none
  let c ← ArrayHiddenIndex.parse ts
  return ArrayHiddenIndex.check c

theorem visible_target : checked r#"var list = []; Object.defineProperties(list, {'3': { set: function(){}, get: function(){}, configurable: false, enumerable: true }}); for(var item in list) { assert.sameValue(item === '3' && list.hasOwnProperty('3'), false, 'Unexpected key'); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArrayHiddenIndex.Wrong.visible_target

end JsProof.Test262.ArrayHiddenIndex.Wrong
