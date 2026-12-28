import Test262BoundMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoundMetadata.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← BoundMetadata.parse ts
  return BoundMetadata.check m helper p

theorem fresh_fields : checked .both true r#"function convert(a,b,c){} verifyProperty(convert.bind(null, 5).bind(false, 6), 'length', { configurable:true, enumerable:false, writable:false, value:1, });"# = some true := by kernel_rfl
theorem blank : checked .both true r#"var temp = Object.defineProperty(function(){}, 'name', { value: Symbol('test') }); assert.sameValue(temp.bind().name, 'bound '); verifyNotWritable(temp.bind(), 'name');"# = some true := by kernel_rfl
theorem renewed : checked .both true r#"function convert(a,b,c){} verifyConfigurable(convert.bind(), 'name'); verifyNotEnumerable(convert.bind(), 'name'); assert.sameValue(convert.bind().name, 'bound convert');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.BoundMetadata.Helper.fresh_fields
#print axioms JsProof.Test262.BoundMetadata.Helper.blank
#print axioms JsProof.Test262.BoundMetadata.Helper.renewed
end JsProof.Test262.BoundMetadata.Helper
