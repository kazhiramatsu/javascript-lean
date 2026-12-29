import Test262IteratorLimits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorLimits.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorLimits.lexAll s | none
  let c ← IteratorLimits.parse ts
  return IteratorLimits.check c

theorem finite_fraction : checked r#"const source=[].values();const xs=[n=>source.take(n),];for(const go of xs){go(-0.4);assert.throws(RangeError,()=>go(-2));assert.throws(RangeError,()=>go(-NaN));}"# = some true := by kernel_rfl
theorem hook_before_big : checked r#"const source=[].values();const xs=[k=>source.drop(k),];const probe={[Symbol.toPrimitive](){return {};}};for(const go of xs){assert.throws(TypeError,()=>go(probe));assert.throws(TypeError,()=>go(0n));}"# = some true := by kernel_rfl
theorem limits : checked r#"const source=[].values();const xs=[v=>source.drop(v),v=>source.take(v),];for(const go of xs){assert.throws(TypeError,()=>go(Symbol('s')));assert.throws(RangeError,()=>go(-Infinity));go(-0);go(Infinity);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorLimits.Ordinary.finite_fraction
#print axioms JsProof.Test262.IteratorLimits.Ordinary.hook_before_big
#print axioms JsProof.Test262.IteratorLimits.Ordinary.limits

end JsProof.Test262.IteratorLimits.Ordinary
