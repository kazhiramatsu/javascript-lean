import Test262DescriptorDiagnostic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorDiagnostic.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorDiagnostic.lexAll s | none
  let c ← DescriptorDiagnostic.parse ts
  return DescriptorDiagnostic.check c

theorem wrong_config : checked r#"var box={n:7};var before=Object.isExtensible(box);Object.seal(box);if (!before){throw new Test262Error('old '+before);}verifyProperty(box,'n',{writable:true,enumerable:true,configurable:true,value:7});"# = some false := by kernel_rfl
theorem wrong_rollback : checked r#"var dest={};dest.memo='z';function send(n){dest.memo=n;}function read(){return 3;}Object.defineProperty(dest,'total',{set:send,get:read,configurable:true,enumerable:true});Object.seal(dest);if(Object.isExtensible(dest)){throw new Test262Error('changed '+Object.isExtensible(dest));}verifyEqualTo(dest,'total',read());verifyWritable(dest,'total','memo');verifyProperty(dest,'total',{configurable:false,enumerable:true});assert.sameValue(dest.memo,'z');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorDiagnostic.Wrong.wrong_config
#print axioms JsProof.Test262.DescriptorDiagnostic.Wrong.wrong_rollback

end JsProof.Test262.DescriptorDiagnostic.Wrong
