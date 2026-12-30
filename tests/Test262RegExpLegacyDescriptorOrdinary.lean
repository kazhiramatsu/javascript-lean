import Test262RegExpLegacyDescriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyDescriptor.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLegacyDescriptor.lexAll s | none
  let c ← RegExpLegacyDescriptor.parse ts
  return RegExpLegacyDescriptor.check c

theorem aliases : checked r#"var desc=Object.getOwnPropertyDescriptor(RegExp,"$+"); assert.sameValue(desc.set,undefined,"?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"$+",{enumerable:false,configurable:true});desc=Object.getOwnPropertyDescriptor(RegExp,"lastParen"); assert.sameValue(desc.set,undefined,"?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"lastParen",{enumerable:false,configurable:true});"# = some true := by kernel_rfl
theorem write_pair : checked r#"var desc=Object.getOwnPropertyDescriptor(RegExp,"$_"); assert.sameValue(typeof desc.set,"function","?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"$_",{enumerable:false,configurable:true});desc=Object.getOwnPropertyDescriptor(RegExp,"input"); assert.sameValue(typeof desc.set,"function","?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"input",{enumerable:false,configurable:true});"# = some true := by kernel_rfl
theorem loop : checked r#"for(let i=1;i<=9;i++){const property='$'+i;const desc=Object.getOwnPropertyDescriptor(RegExp,property); assert.sameValue(desc.set,undefined,property+"?"); assert.sameValue(typeof desc.get,"function",property+"?"); verifyProperty(RegExp,property,{enumerable:false,configurable:true});}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpLegacyDescriptor.Ordinary.aliases
#print axioms JsProof.Test262.RegExpLegacyDescriptor.Ordinary.write_pair
#print axioms JsProof.Test262.RegExpLegacyDescriptor.Ordinary.loop

end JsProof.Test262.RegExpLegacyDescriptor.Ordinary
