import Test262RegExpLegacyDescriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyDescriptor.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLegacyDescriptor.lexAll s | none
  let c ← RegExpLegacyDescriptor.parse ts
  return RegExpLegacyDescriptor.check c

theorem unexpected_setter : checked r#"var desc=Object.getOwnPropertyDescriptor(RegExp,"leftContext"); assert.sameValue(typeof desc.set,"function","?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"leftContext",{enumerable:false,configurable:true});"# = some false := by kernel_rfl
theorem flag : checked r#"var desc=Object.getOwnPropertyDescriptor(RegExp,"$_"); assert.sameValue(typeof desc.set,"function","?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"$_",{enumerable:false,configurable:false});desc=Object.getOwnPropertyDescriptor(RegExp,"input"); assert.sameValue(typeof desc.set,"function","?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"input",{enumerable:false,configurable:true});"# = some false := by kernel_rfl
theorem deleted : checked r#"var desc=Object.getOwnPropertyDescriptor(RegExp,"$&"); assert.sameValue(desc.set,undefined,"?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"$&",{enumerable:false,configurable:true});desc=Object.getOwnPropertyDescriptor(RegExp,"$&"); assert.sameValue(desc.set,undefined,"?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"$&",{enumerable:false,configurable:true});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLegacyDescriptor.Wrong.unexpected_setter
#print axioms JsProof.Test262.RegExpLegacyDescriptor.Wrong.flag
#print axioms JsProof.Test262.RegExpLegacyDescriptor.Wrong.deleted

end JsProof.Test262.RegExpLegacyDescriptor.Wrong
