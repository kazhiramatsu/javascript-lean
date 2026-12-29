import Test262JSONNonHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONNonHook.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONNonHook.lexAll s | none
  let c ← JSONNonHook.parse ts
  return JSONNonHook.check c

theorem pattern : checked r#"assert.sameValue(JSON.stringify({toJSON:/abc/}),'{"toJSON":{}}');"# = some true := by kernel_rfl
theorem letter : checked r#"assert.sameValue(JSON.stringify({toJSON:/*prefix*/ /Z/ /*suffix*/}),'{"toJSON":{}}');"# = some true := by kernel_rfl
theorem ordinary : checked r#"assert.sameValue(JSON.stringify({toJSON:17}),'{"toJSON":17}');assert.sameValue(JSON.stringify({toJSON:undefined}),'{}');assert.sameValue(JSON.stringify({toJSON:[]}),'{"toJSON":[]}');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONNonHook.Ordinary.pattern
#print axioms JsProof.Test262.JSONNonHook.Ordinary.letter
#print axioms JsProof.Test262.JSONNonHook.Ordinary.ordinary

end JsProof.Test262.JSONNonHook.Ordinary
