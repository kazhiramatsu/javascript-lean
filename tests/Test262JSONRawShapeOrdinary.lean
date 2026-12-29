import Test262JSONRawShape
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRawShape.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONRawShape.lexAll s | none
  let c ← JSONRawShape.parse ts
  return JSONRawShape.check c

theorem lexeme : checked r#"function inspectRaw(entry,source){assert.sameValue(Object.getPrototypeOf(entry),null);assert(Object.hasOwn(entry,'rawJSON'));assert.compareArray(Object.getOwnPropertyNames(entry),['rawJSON']);assert.compareArray(Object.getOwnPropertySymbols(entry),[]);assert.sameValue(entry.rawJSON,source);}inspectRaw(JSON.rawJSON('3.000'),'3.000');"# = some true := by kernel_rfl
theorem representation : checked r#"function inspectRaw(entry,source){assert.sameValue(Object.getPrototypeOf(entry),null);assert(Object.hasOwn(entry,'rawJSON'));assert.compareArray(Object.getOwnPropertyNames(entry),['rawJSON']);assert.compareArray(Object.getOwnPropertySymbols(entry),[]);assert.sameValue(entry.rawJSON,source);}inspectRaw(JSON.rawJSON(1.50),'1.5');inspectRaw(JSON.rawJSON(1250n),'1250');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONRawShape.Ordinary.lexeme
#print axioms JsProof.Test262.JSONRawShape.Ordinary.representation

end JsProof.Test262.JSONRawShape.Ordinary
