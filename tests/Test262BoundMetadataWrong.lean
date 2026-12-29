import Test262BoundMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoundMetadata.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← BoundMetadata.parse ts
  return BoundMetadata.check m helper p

theorem inherited : checked .both false r#"function convert(a,b,c){} Object.setPrototypeOf(convert, {length: 55}); assert(delete convert.length); var wrapped = Function.prototype.bind.call(convert, null, 3); assert.sameValue(wrapped.length, 54);"# = some false := by kernel_rfl
theorem truncated : checked .both false r#"function convert(a,b,c){} Object.defineProperty(convert, 'length', { value: 2147483649 }); assert.sameValue(convert.bind().length, 1);"# = some false := by kernel_rfl
theorem zero : checked .both false r#"function convert(a,b,c){} Object.defineProperty(convert, 'length', { value: -0 }); assert.sameValue(convert.bind().length, -0);"# = some false := by kernel_rfl
theorem object_coercion : checked .both false r#"var temp = Object.defineProperty(function(){}, 'length', { value: new Number(8) }); assert.sameValue(temp.bind().length, 8);"# = some false := by kernel_rfl
theorem no_throw : checked .both false r#"function convert(a,b,c){} assert.throws(Test262Error, function(){ convert.bind(1); });"# = some false := by kernel_rfl
theorem extra_space : checked .both false r#"function convert(a,b,c){} Object.defineProperty(convert, 'name', { value: null }); assert.sameValue(convert.bind(null, 5).bind(false, 6).name, 'bound bound');"# = some false := by kernel_rfl
theorem frozen : checked .both true r#"function convert(a,b,c){} verifyNotConfigurable(convert.bind(), 'length');"# = some false := by kernel_rfl
theorem changed : checked .both true r#"function convert(a,b,c){} verifyProperty(convert.bind(null, 5).bind(false, 6), 'name', { value: 'bound convert' });"# = some false := by kernel_rfl

#print axioms JsProof.Test262.BoundMetadata.Wrong.inherited
#print axioms JsProof.Test262.BoundMetadata.Wrong.truncated
#print axioms JsProof.Test262.BoundMetadata.Wrong.zero
#print axioms JsProof.Test262.BoundMetadata.Wrong.object_coercion
#print axioms JsProof.Test262.BoundMetadata.Wrong.no_throw
#print axioms JsProof.Test262.BoundMetadata.Wrong.extra_space
#print axioms JsProof.Test262.BoundMetadata.Wrong.frozen
#print axioms JsProof.Test262.BoundMetadata.Wrong.changed
end JsProof.Test262.BoundMetadata.Wrong
