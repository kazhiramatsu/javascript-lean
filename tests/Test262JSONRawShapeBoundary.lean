import Test262JSONRawShape
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRawShape.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONRawShape.lexAll s | return false
  return (JSONRawShape.parse ts).isSome

theorem excluded_renamed : admitted r#"function inspectRaw(entry,source){assert.sameValue(Object.getPrototypeOf(entry),null);assert(Object.hasOwn(entry,'rawJSON'));assert.compareArray(Object.getOwnPropertyNames(entry),['rawJSON']);assert.compareArray(Object.getOwnPropertySymbols(entry),[]);assert.sameValue(entry.rawJSON,source);}guess(JSON.rawJSON('3.000'),'3.000');"# = false := by kernel_rfl
theorem excluded_wrong_target : admitted r#"function inspectRaw(entry,source){assert.sameValue(Object.getPrototypeOf(entry),null);assert(Object.hasOwn(entry,'rawJSON'));assert.compareArray(Object.getOwnPropertyNames(entry),['rawJSON']);assert.compareArray(Object.getOwnPropertySymbols(entry),[]);assert.sameValue(source.rawJSON,source);}inspectRaw(JSON.rawJSON('3.000'),'3.000');"# = false := by kernel_rfl
theorem excluded_shadowed : admitted r#"function inspectRaw(entry,entry){assert.sameValue(Object.getPrototypeOf(entry),null);assert(Object.hasOwn(entry,'rawJSON'));assert.compareArray(Object.getOwnPropertyNames(entry),['rawJSON']);assert.compareArray(Object.getOwnPropertySymbols(entry),[]);assert.sameValue(entry.rawJSON,source);}inspectRaw(JSON.rawJSON('3.000'),'3.000');"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"function inspectRaw(entry,source){assert.sameValue(Object.getPrototypeOf(entry),null);assert(Object.hasOwn(entry,'rawJSON'));assert.compareArray(Object.getOwnPropertyNames(entry),['rawJSON']);assert.compareArray(Object.getOwnPropertySymbols(entry),[]);assert.sameValue(entry.rawJSON,source);}inspectRaw(JSON.rawJSON('3.000'),'3.000');JSON.rawJSON(1);"# = false := by kernel_rfl
theorem excluded_uncalled : admitted r#"function inspectRaw(entry,source){assert.sameValue(Object.getPrototypeOf(entry),null);assert(Object.hasOwn(entry,'rawJSON'));assert.compareArray(Object.getOwnPropertyNames(entry),['rawJSON']);assert.compareArray(Object.getOwnPropertySymbols(entry),[]);assert.sameValue(entry.rawJSON,source);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONRawShape.Boundary.excluded_renamed
#print axioms JsProof.Test262.JSONRawShape.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.JSONRawShape.Boundary.excluded_shadowed
#print axioms JsProof.Test262.JSONRawShape.Boundary.excluded_trailing
#print axioms JsProof.Test262.JSONRawShape.Boundary.excluded_uncalled

end JsProof.Test262.JSONRawShape.Boundary
