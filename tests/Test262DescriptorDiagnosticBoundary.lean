import Test262DescriptorDiagnostic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorDiagnostic.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DescriptorDiagnostic.lexAll s | return false
  return (DescriptorDiagnostic.parse ts).isSome

theorem excluded_status : admitted r#"var box={n:7};var before=Object.isExtensible(box);Object.seal(box);if (!before){throw new Test262Error('old '+before+);}verifyProperty(box,'n',{writable:true,enumerable:true,configurable:false,value:7});"# = false := by kernel_rfl
theorem excluded_bad_read : admitted r#"var dest={};dest.memo='z';function send(n){dest.memo=n;}function read(){return 3;}Object.defineProperty(dest,'total',{set:send,get:read,configurable:true,enumerable:true});Object.seal(dest);if(Object.isExtensible(dest)){throw new Test262Error('changed '+Object.isSealed(dest));}verifyEqualTo(dest,'total',read());verifyWritable(dest,'total','memo');verifyProperty(dest,'total',{configurable:false,enumerable:true});assert.sameValue(dest.memo,3);"# = false := by kernel_rfl
theorem excluded_broken : admitted r#"var box={n:7};var before=Object.isExtensible(box);Object.seal(box);if (!before){throw
new Test262Error('old '+before);}verifyProperty(box,'n',{writable:true,enumerable:true,configurable:false,value:7});"# = false := by kernel_rfl
theorem excluded_missing_throw : admitted r#"var box={n:7};var before=Object.isExtensible(box);Object.seal(box);if (!before){new Test262Error('old '+before);}verifyProperty(box,'n',{writable:true,enumerable:true,configurable:false,value:7});"# = false := by kernel_rfl
theorem excluded_missing_plus : admitted r#"var box={n:7};var before=Object.isExtensible(box);Object.seal(box);if (!before){throw new Test262Error('old 'before);}verifyProperty(box,'n',{writable:true,enumerable:true,configurable:false,value:7});"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorDiagnostic.Boundary.excluded_status
#print axioms JsProof.Test262.DescriptorDiagnostic.Boundary.excluded_bad_read
#print axioms JsProof.Test262.DescriptorDiagnostic.Boundary.excluded_broken
#print axioms JsProof.Test262.DescriptorDiagnostic.Boundary.excluded_missing_throw
#print axioms JsProof.Test262.DescriptorDiagnostic.Boundary.excluded_missing_plus

end JsProof.Test262.DescriptorDiagnostic.Boundary
