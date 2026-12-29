import Test262JSONNonHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONNonHook.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONNonHook.lexAll s | none
  let c ← JSONNonHook.parse ts
  return JSONNonHook.check c

theorem enumerated : checked r#"assert.sameValue(JSON.stringify({toJSON:/rx/}),'{"toJSON":{"lastIndex":0}}');"# = some false := by kernel_rfl
theorem called : checked r#"assert.sameValue(JSON.stringify({toJSON:[]}),'{}');"# = some false := by kernel_rfl
theorem coerced : checked r#"assert.sameValue(JSON.stringify({toJSON:true}),'{"toJSON":"true"}');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONNonHook.Wrong.enumerated
#print axioms JsProof.Test262.JSONNonHook.Wrong.called
#print axioms JsProof.Test262.JSONNonHook.Wrong.coerced

end JsProof.Test262.JSONNonHook.Wrong
