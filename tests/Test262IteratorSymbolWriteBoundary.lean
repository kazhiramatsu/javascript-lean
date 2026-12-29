import Test262IteratorSymbolWrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorSymbolWrite.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorSymbolWrite.lexAll s | return false
  return (IteratorSymbolWrite.parse ts).isSome

theorem excluded_shadow : admitted r#"Symbol=undefined;assert.throws(TypeError,()=>Symbol.iterator);const Symbol=[3,5].values();assert.sameValue(Symbol.map(n=>n+2).next().value,5,'ok');"# = false := by kernel_rfl
theorem excluded_assert_shadow : admitted r#"Symbol=undefined;assert.throws(TypeError,()=>Symbol.iterator);const assert=[3,5].values();assert.sameValue(assert.map(n=>n+2).next().value,5,'ok');"# = false := by kernel_rfl
theorem excluded_global_binding : admitted r#"const Symbol=undefined;assert.throws(TypeError,()=>Symbol.iterator);const xs=[3,5].values();assert.sameValue(xs.map(n=>n+2).next().value,5,'ok');"# = false := by kernel_rfl
theorem excluded_ctor : admitted r#"Symbol=undefined;assert.throws(TypeError,()=>Symbol.valueOf);const xs=[3,5].values();assert.sameValue(xs.map(n=>n+2).next().value,5,'ok');"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"Symbol=undefined;assert.throws(TypeError,()=>Symbol.iterator);const xs=[3,5].values();assert.sameValue(alien.map(n=>n+2).next().value,5,'ok');"# = false := by kernel_rfl
theorem excluded_mapper : admitted r#"Symbol=undefined;assert.throws(TypeError,()=>Symbol.iterator);const xs=[3,5].values();assert.sameValue(xs.map(n=>x+2).next().value,5,'ok');"# = false := by kernel_rfl
theorem excluded_skipped : admitted r#"assert.throws(TypeError,()=>Symbol.iterator);const xs=[3,5].values();assert.sameValue(xs.map(n=>n+2).next().value,5,'ok');"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"Symbol=undefined;assert.throws(TypeError,()
=>Symbol.iterator);const xs=[3,5].values();assert.sameValue(xs.map(n=>n+2).next().value,5,'ok');"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorSymbolWrite.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorSymbolWrite.Boundary.excluded_assert_shadow
#print axioms JsProof.Test262.IteratorSymbolWrite.Boundary.excluded_global_binding
#print axioms JsProof.Test262.IteratorSymbolWrite.Boundary.excluded_ctor
#print axioms JsProof.Test262.IteratorSymbolWrite.Boundary.excluded_unbound
#print axioms JsProof.Test262.IteratorSymbolWrite.Boundary.excluded_mapper
#print axioms JsProof.Test262.IteratorSymbolWrite.Boundary.excluded_skipped
#print axioms JsProof.Test262.IteratorSymbolWrite.Boundary.excluded_arrow

end JsProof.Test262.IteratorSymbolWrite.Boundary
