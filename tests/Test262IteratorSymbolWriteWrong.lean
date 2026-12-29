import Test262IteratorSymbolWrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorSymbolWrite.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorSymbolWrite.lexAll s | none
  let c ← IteratorSymbolWrite.parse ts
  return IteratorSymbolWrite.check c

theorem error_class : checked r#"Symbol=undefined;assert.throws(RangeError,()=>Symbol.iterator);const xs=[3,5].values();assert.sameValue(xs.map(n=>n+2).next().value,5,'ok');"# = some false := by kernel_rfl
theorem wrong_item : checked r#"Symbol=undefined;assert.throws(TypeError,()=>Symbol.iterator);const xs=[3,5].values();assert.sameValue(xs.map(n=>n+2).next().value,7,'ok');"# = some false := by kernel_rfl
theorem wrong_empty : checked r#"Symbol=undefined;assert.throws(TypeError,()=>Symbol.iterator);const xs=[].values();assert.sameValue(xs.map(n=>n+2).next().value,2);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorSymbolWrite.Wrong.error_class
#print axioms JsProof.Test262.IteratorSymbolWrite.Wrong.wrong_item
#print axioms JsProof.Test262.IteratorSymbolWrite.Wrong.wrong_empty

end JsProof.Test262.IteratorSymbolWrite.Wrong
