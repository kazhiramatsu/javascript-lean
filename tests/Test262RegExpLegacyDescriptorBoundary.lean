import Test262RegExpLegacyDescriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyDescriptor.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpLegacyDescriptor.lexAll s | return false
  return (RegExpLegacyDescriptor.parse ts).isSome

theorem excluded_wrong_field : admitted r#"var desc=Object.getOwnPropertyDescriptor(RegExp,"$+"); assert.sameValue(desc.get,undefined,"?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"$+",{enumerable:false,configurable:true});desc=Object.getOwnPropertyDescriptor(RegExp,"lastParen"); assert.sameValue(desc.set,undefined,"?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"lastParen",{enumerable:false,configurable:true});"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"var desc=Object.getOwnPropertyDescriptor(RegExp,"$+"); assert.sameValue(desc.set,undefined,"?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"verifyProperty(RegExp,"$+"",{enumerable:false,configurable:true});desc=Object.getOwnPropertyDescriptor(RegExp,"lastParen"); assert.sameValue(desc.set,undefined,"?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"lastParen",{enumerable:false,configurable:true});"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"desc=Object.getOwnPropertyDescriptor(RegExp,"$+"); assert.sameValue(desc.set,undefined,"?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"$+",{enumerable:false,configurable:true});desc=Object.getOwnPropertyDescriptor(RegExp,"lastParen"); assert.sameValue(desc.set,undefined,"?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"lastParen",{enumerable:false,configurable:true});"# = false := by kernel_rfl
theorem excluded_scope : admitted r#"var desc=Object.getOwnPropertyDescriptor(RegExp,"$+"); assert.sameValue(desc.set,undefined,property+"!"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"$+",{enumerable:false,configurable:true});desc=Object.getOwnPropertyDescriptor(RegExp,"lastParen"); assert.sameValue(desc.set,undefined,"?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"lastParen",{enumerable:false,configurable:true});"# = false := by kernel_rfl
theorem excluded_bound : admitted r#"for(let i=1;i<=10;i++){const property='$'+i;const desc=Object.getOwnPropertyDescriptor(RegExp,property); assert.sameValue(desc.set,undefined,property+"?"); assert.sameValue(typeof desc.get,"function",property+"?"); verifyProperty(RegExp,property,{enumerable:false,configurable:true});}"# = false := by kernel_rfl
theorem excluded_postfix : admitted r#"for(let i=1;i<=9;i
++){const property='$'+i;const desc=Object.getOwnPropertyDescriptor(RegExp,property); assert.sameValue(desc.set,undefined,property+"?"); assert.sameValue(typeof desc.get,"function",property+"?"); verifyProperty(RegExp,property,{enumerable:false,configurable:true});}"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var desc=Object.getOwnPropertyDescriptor(RegExp,"$_"); assert.sameValue(typeof desc.set,"function","?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"$_",{enumerable:false,configurable:true});desc=Object.getOwnPropertyDescriptor(RegExp,"input"); assert.sameValue(typeof desc.set,"function","?"); assert.sameValue(typeof desc.get,"function","?"); verifyProperty(RegExp,"input",{enumerable:false,configurable:true});RegExp.$1;"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLegacyDescriptor.Boundary.excluded_wrong_field
#print axioms JsProof.Test262.RegExpLegacyDescriptor.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.RegExpLegacyDescriptor.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpLegacyDescriptor.Boundary.excluded_scope
#print axioms JsProof.Test262.RegExpLegacyDescriptor.Boundary.excluded_bound
#print axioms JsProof.Test262.RegExpLegacyDescriptor.Boundary.excluded_postfix
#print axioms JsProof.Test262.RegExpLegacyDescriptor.Boundary.excluded_tail

end JsProof.Test262.RegExpLegacyDescriptor.Boundary
