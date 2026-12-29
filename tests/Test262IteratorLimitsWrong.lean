import Test262IteratorLimits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorLimits.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorLimits.lexAll s | none
  let c ← IteratorLimits.parse ts
  return IteratorLimits.check c

theorem bad_rounding : checked r#"const source=[].values();const xs=[v=>source.take(v),];for(const go of xs){assert.throws(RangeError,()=>go(-0.8));}"# = some false := by kernel_rfl
theorem hook_range : checked r#"const source=[].values();const xs=[k=>source.drop(k),];const probe={[Symbol.toPrimitive](){return {};}};for(const go of xs){assert.throws(RangeError,()=>go(probe));assert.throws(TypeError,()=>go(0n));}"# = some false := by kernel_rfl
theorem negative_normal : checked r#"const source=[].values();const xs=[n=>source.take(n),];for(const go of xs){go(-0.4);assert.throws(TypeError,()=>go(-2));assert.throws(RangeError,()=>go(-NaN));}"# = some false := by kernel_rfl
theorem negated_nan : checked r#"const source=[].values();const xs=[n=>source.take(n),];for(const go of xs){go(-0.4);assert.throws(RangeError,()=>go(-2));assert.throws(TypeError,()=>go(-NaN));}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorLimits.Wrong.bad_rounding
#print axioms JsProof.Test262.IteratorLimits.Wrong.hook_range
#print axioms JsProof.Test262.IteratorLimits.Wrong.negative_normal
#print axioms JsProof.Test262.IteratorLimits.Wrong.negated_nan

end JsProof.Test262.IteratorLimits.Wrong
