import Test262EnumerateArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateArguments.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateArguments.lexAll s | none
  let c ← EnumerateArguments.parse ts
  return EnumerateArguments.check c

theorem shorter : checked r#"function audit(k,l){var names=Object.keys(arguments);if(names.length===1&&names[0] in arguments)return true;}assert(audit(44));"# = some true := by kernel_rfl
theorem extras : checked r#"function gather(){var list=Object.keys(arguments);if(list.length===2&&list[1] in arguments)return true;}assert(gather(false,'ok'));"# = some true := by kernel_rfl
theorem parallel : checked r#"var pack=function(k){return arguments;};var hold=pack(42);var saved=[];for(var key in hold){if(hold.hasOwnProperty(key)){saved.push(key);}}var names=Object.keys(hold);for(var j in names){assert.sameValue(saved[j],names[j]);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EnumerateArguments.Ordinary.shorter
#print axioms JsProof.Test262.EnumerateArguments.Ordinary.extras
#print axioms JsProof.Test262.EnumerateArguments.Ordinary.parallel

end JsProof.Test262.EnumerateArguments.Ordinary
