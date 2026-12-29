import Test262IteratorSymbolWrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorSymbolWrite.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorSymbolWrite.lexAll s | none
  let c ← IteratorSymbolWrite.parse ts
  return IteratorSymbolWrite.check c

theorem clobbered : checked r#"Symbol=undefined;assert.throws(TypeError,()=>Symbol.iterator);const xs=[3,5].values();assert.sameValue(xs.map(n=>n+2).next().value,5,'ok');"# = some true := by kernel_rfl
theorem empty : checked r#"Symbol=undefined;assert.throws(TypeError,()=>Symbol.iterator);const xs=[].values();assert.sameValue(xs.map(n=>n+2).next().value,undefined);"# = some true := by kernel_rfl
theorem product : checked r#"Symbol=undefined;assert.throws(TypeError,()=>Symbol.iterator);const xs=[3,5].values();assert.sameValue(xs.map(n=>n*3).next().value,9);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorSymbolWrite.Ordinary.clobbered
#print axioms JsProof.Test262.IteratorSymbolWrite.Ordinary.empty
#print axioms JsProof.Test262.IteratorSymbolWrite.Ordinary.product

end JsProof.Test262.IteratorSymbolWrite.Ordinary
