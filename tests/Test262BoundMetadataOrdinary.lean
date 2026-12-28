import Test262BoundMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoundMetadata.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← BoundMetadata.parse ts
  return BoundMetadata.check m helper p

theorem fractional : checked .both false r#"function convert(a,b,c){} Object.defineProperty(convert, 'length', { value: 8.75 }); assert.sameValue(convert.bind(null, 5).bind(false, 6).length, 6);"# = some true := by kernel_rfl
theorem borrowed : checked .both false r#"function convert(a,b,c){} Object.setPrototypeOf(convert, {length: 55}); assert(delete convert.length); var wrapped = Function.prototype.bind.call(convert, null, 3); assert.sameValue(wrapped.length, 0);"# = some true := by kernel_rfl
theorem propagation : checked .both false r#"function convert(a,b,c){} Object.defineProperty(convert, 'length', { get: function(){throw new Test262Error();} }); assert.throws(Test262Error, function(){ convert.bind(1); });Object.defineProperty(convert, 'length', { value: 6 }); assert.sameValue(convert.bind().length, 6);"# = some true := by kernel_rfl
theorem exception : checked .both false r#"function convert(a,b,c){} Object.defineProperty(convert, 'name', { get: function(){throw new Test262Error();} }); assert.throws(Test262Error, function(){ convert.bind(1); });"# = some true := by kernel_rfl
theorem boxed : checked .both false r#"var temp = Object.defineProperty(function(){}, 'length', { value: new Number(5) }); assert.sameValue(temp.bind().length, 0);"# = some true := by kernel_rfl
theorem no_coercion : checked .both false r#"function convert(a,b,c){} Object.defineProperty(convert, 'length', { value: '55' }); assert.sameValue(convert.bind().length, 0);"# = some true := by kernel_rfl
theorem unbounded : checked .both false r#"function convert(a,b,c){} Object.defineProperty(convert, 'length', { value: Infinity }); assert.sameValue(convert.bind(null, 5).bind(false, 6).length, Infinity);"# = some true := by kernel_rfl
theorem unicode : checked .both false r#"function convert(a,b,c){} Object.defineProperty(convert, 'name', { value: 'x\uD81C\uDC33' }); assert.sameValue(convert.bind(null, 5).bind(false, 6).name, 'bound bound x\uD81C\uDC33');"# = some true := by kernel_rfl
theorem rounding : checked .both false r#"function convert(a,b,c){} Object.defineProperty(convert, 'length', { value: Number.MAX_SAFE_INTEGER }); assert.sameValue(convert.bind(null, 5).bind(false, 6).length, 9007199254740989);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.BoundMetadata.Ordinary.fractional
#print axioms JsProof.Test262.BoundMetadata.Ordinary.borrowed
#print axioms JsProof.Test262.BoundMetadata.Ordinary.propagation
#print axioms JsProof.Test262.BoundMetadata.Ordinary.exception
#print axioms JsProof.Test262.BoundMetadata.Ordinary.boxed
#print axioms JsProof.Test262.BoundMetadata.Ordinary.no_coercion
#print axioms JsProof.Test262.BoundMetadata.Ordinary.unbounded
#print axioms JsProof.Test262.BoundMetadata.Ordinary.unicode
#print axioms JsProof.Test262.BoundMetadata.Ordinary.rounding
end JsProof.Test262.BoundMetadata.Ordinary
