import Test262JSONRawShape
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRawShape.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONRawShape.lexAll s | none
  let c ← JSONRawShape.parse ts
  return JSONRawShape.check c

theorem bad_spelling : checked r#"function inspectRaw(entry,source){assert.sameValue(Object.getPrototypeOf(entry),null);assert(Object.hasOwn(entry,'rawJSON'));assert.compareArray(Object.getOwnPropertyNames(entry),['rawJSON']);assert.compareArray(Object.getOwnPropertySymbols(entry),[]);assert.sameValue(entry.rawJSON,source);}inspectRaw(JSON.rawJSON('3.000'),'3');"# = some false := by kernel_rfl
theorem bad_keys : checked r#"function inspectRaw(entry,source){assert.sameValue(Object.getPrototypeOf(entry),null);assert(Object.hasOwn(entry,'rawJSON'));assert.compareArray(Object.getOwnPropertyNames(entry),['value']);assert.compareArray(Object.getOwnPropertySymbols(entry),[]);assert.sameValue(entry.rawJSON,source);}inspectRaw(JSON.rawJSON('3.000'),'3.000');"# = some false := by kernel_rfl
theorem has_own : checked r#"function inspectRaw(entry,source){assert.sameValue(Object.getPrototypeOf(entry),null);assert(Object.hasOwn(entry,'x'));assert.compareArray(Object.getOwnPropertyNames(entry),['rawJSON']);assert.compareArray(Object.getOwnPropertySymbols(entry),[]);assert.sameValue(entry.rawJSON,source);}inspectRaw(JSON.rawJSON('3.000'),'3.000');"# = some false := by kernel_rfl
theorem unexpected_symbol : checked r#"function inspectRaw(entry,source){assert.sameValue(Object.getPrototypeOf(entry),null);assert(Object.hasOwn(entry,'rawJSON'));assert.compareArray(Object.getOwnPropertyNames(entry),['rawJSON']);assert.compareArray(Object.getOwnPropertySymbols(entry),['x']);assert.sameValue(entry.rawJSON,source);}inspectRaw(JSON.rawJSON('3.000'),'3.000');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONRawShape.Wrong.bad_spelling
#print axioms JsProof.Test262.JSONRawShape.Wrong.bad_keys
#print axioms JsProof.Test262.JSONRawShape.Wrong.has_own
#print axioms JsProof.Test262.JSONRawShape.Wrong.unexpected_symbol

end JsProof.Test262.JSONRawShape.Wrong
