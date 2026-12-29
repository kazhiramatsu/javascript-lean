import Test262IteratorLimits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorLimits.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorLimits.lexAll s | return false
  return (IteratorLimits.parse ts).isSome

theorem excluded_space : admitted r#"const source=[].values();const xs=[k=>source.drop(k),];const probe={[Symbol.toPrimitive](){return {};}};for(const go of xs){assert.throws(TypeError,()=>go(probe));assert.throws(TypeError,()=>go(0 n));}"# = false := by kernel_rfl
theorem excluded_inside : admitted r#"const source=[].values();const xs=[k=>source.drop(k),];const probe={[Symbol.toPrimitive](){return {};}};for(const go of xs){assert.throws(TypeError,()=>go(probe));assert.throws(TypeError,()=>go(0/**/n));}"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"const source=[].values();const xs=[k=>source.drop(k),];const probe={[Symbol.toPrimitive](){return {};}};for(const go of xs){assert.throws(TypeError,()=>go(probe));assert.throws(TypeError,()=>go(0n0));}"# = false := by kernel_rfl
theorem excluded_not_zero : admitted r#"const source=[].values();const xs=[k=>source.drop(k),];const probe={[Symbol.toPrimitive](){return {};}};for(const go of xs){assert.throws(TypeError,()=>go(probe));assert.throws(TypeError,()=>go(1n));}"# = false := by kernel_rfl
theorem excluded_point : admitted r#"const source=[].values();const xs=[n=>source.take(n),];for(const go of xs){go(-0 .4);assert.throws(RangeError,()=>go(-2));assert.throws(RangeError,()=>go(-NaN));}"# = false := by kernel_rfl
theorem excluded_wrong_hook : admitted r#"const source=[].values();const xs=[k=>source.drop(k),];const probe={[Symbol.iterator](){return {};}};for(const go of xs){assert.throws(TypeError,()=>go(probe));assert.throws(TypeError,()=>go(0n));}"# = false := by kernel_rfl
theorem excluded_asi : admitted r#"const source=[].values();const xs=[k=>source.drop(k),];const probe={[Symbol.toPrimitive](){return
{};}};for(const go of xs){assert.throws(TypeError,()=>go(probe));assert.throws(TypeError,()=>go(0n));}"# = false := by kernel_rfl
theorem excluded_scope : admitted r#"const source=[].values();const xs=[v=>source.drop(v),v=>source.take(v),];for(const xs of xs){assert.throws(TypeError,()=>go(Symbol('s')));assert.throws(RangeError,()=>go(-Infinity));go(-0);go(Infinity);}"# = false := by kernel_rfl
theorem excluded_replaced : admitted r#"const source=[].values();const xs=[source=>source.take(source),];for(const go of xs){go(-0.4);assert.throws(RangeError,()=>go(-2));assert.throws(RangeError,()=>go(-NaN));}"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"const source=[].values();const xs=[n=>source.take(n),];for(const go of xs){go(-0.4);assert.throws(RangeError,()=>go(-2));assert.throws(RangeError,()=>go(-NaN));}source.next();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorLimits.Boundary.excluded_space
#print axioms JsProof.Test262.IteratorLimits.Boundary.excluded_inside
#print axioms JsProof.Test262.IteratorLimits.Boundary.excluded_suffix
#print axioms JsProof.Test262.IteratorLimits.Boundary.excluded_not_zero
#print axioms JsProof.Test262.IteratorLimits.Boundary.excluded_point
#print axioms JsProof.Test262.IteratorLimits.Boundary.excluded_wrong_hook
#print axioms JsProof.Test262.IteratorLimits.Boundary.excluded_asi
#print axioms JsProof.Test262.IteratorLimits.Boundary.excluded_scope
#print axioms JsProof.Test262.IteratorLimits.Boundary.excluded_replaced
#print axioms JsProof.Test262.IteratorLimits.Boundary.excluded_extra

end JsProof.Test262.IteratorLimits.Boundary
