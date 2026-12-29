import Test262EnumerateArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateArguments.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EnumerateArguments.lexAll s | return false
  return (EnumerateArguments.parse ts).isSome

theorem excluded_shadow : admitted r#"function audit(k,names){var names=Object.keys(arguments);if(names.length===1&&names[0] in arguments)return true;}assert(audit(44));"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"function audit(k,k){var names=Object.keys(arguments);if(names.length===1&&names[0] in arguments)return true;}assert(audit(44));"# = false := by kernel_rfl
theorem excluded_mixed : admitted r#"function gather(){var list=Object.keys(arguments);if(list.length===2&&other[1] in arguments)return true;}assert(gather(false,'ok'));"# = false := by kernel_rfl
theorem excluded_different_keys : admitted r#"var pack=function(k){return arguments;};var hold=pack(42);var saved=[];for(var key in hold){if(hold.hasOwnProperty(key)){saved.push(key);}}var names=Object.keys(hold);for(var j in names){assert.sameValue(saved[key],names[j]);}"# = false := by kernel_rfl
theorem excluded_same_array : admitted r#"var pack=function(k){return arguments;};var hold=pack(42);var saved=[];for(var key in hold){if(hold.hasOwnProperty(key)){saved.push(key);}}var saved=Object.keys(hold);for(var j in names){assert.sameValue(saved[j],names[j]);}"# = false := by kernel_rfl
theorem excluded_mutation : admitted r#"var pack=function(k){return arguments;};var hold=pack(42);var saved=[];for(var key in hold){if(hold.hasOwnProperty(key)){hold.push(key);}}var names=Object.keys(hold);for(var j in names){assert.sameValue(saved[j],names[j]);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateArguments.Boundary.excluded_shadow
#print axioms JsProof.Test262.EnumerateArguments.Boundary.excluded_duplicate
#print axioms JsProof.Test262.EnumerateArguments.Boundary.excluded_mixed
#print axioms JsProof.Test262.EnumerateArguments.Boundary.excluded_different_keys
#print axioms JsProof.Test262.EnumerateArguments.Boundary.excluded_same_array
#print axioms JsProof.Test262.EnumerateArguments.Boundary.excluded_mutation

end JsProof.Test262.EnumerateArguments.Boundary
