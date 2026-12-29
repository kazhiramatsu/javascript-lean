import Test262EnumerateGlobalMap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateGlobalMap.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EnumerateGlobalMap.lexAll s | return false
  return (EnumerateGlobalMap.parse ts).isSome

theorem excluded_wrong_array : admitted r#"var observed = Object.getOwnPropertyNames(this); var targets = ["Map","JSON","Date","Date","parseInt"]; var seen = {}; for(var n in observed){seen[observed[n]]=true;} for(var j in targets){assert(seen[observed[j]],"observed");}"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"var observed = Object.getOwnPropertyNames(this); var targets = ["Map","JSON","Date","Date","parseInt"]; var seen = {}; for(var n in observed){seen[observed[j]]=true;} for(var j in targets){assert(seen[targets[j]],"observed");}"# = false := by kernel_rfl
theorem excluded_sparse : admitted r#"var observed = Object.getOwnPropertyNames(this); var targets = ["Map",,"JSON","Date","Date","parseInt"]; var seen = {}; for(var n in observed){seen[observed[n]]=true;} for(var j in targets){assert(seen[targets[j]],"observed");}"# = false := by kernel_rfl
theorem excluded_rebind : admitted r#"var Object = Object.getOwnPropertyNames(this); var targets = ["Map","JSON","Date","Date","parseInt"]; var seen = {}; for(var n in Object){seen[Object[n]]=true;} for(var j in targets){assert(seen[targets[j]],"Object");}"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var observed = Object.getOwnPropertyNames(this); var observed = ["Map","JSON","Date","Date","parseInt"]; var seen = {}; for(var n in observed){seen[observed[n]]=true;} for(var j in observed){assert(seen[observed[j]],"observed");}"# = false := by kernel_rfl
theorem excluded_early_exit : admitted r#"var observed = Object.getOwnPropertyNames(this); var targets = ["Map","JSON","Date","Date","parseInt"]; var seen = {}; for(var n in observed){seen[observed[n]]=true;break;} for(var j in targets){assert(seen[targets[j]],"observed");}"# = false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateGlobalMap.Boundary.excluded_wrong_array
#print axioms JsProof.Test262.EnumerateGlobalMap.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.EnumerateGlobalMap.Boundary.excluded_sparse
#print axioms JsProof.Test262.EnumerateGlobalMap.Boundary.excluded_rebind
#print axioms JsProof.Test262.EnumerateGlobalMap.Boundary.excluded_alias
#print axioms JsProof.Test262.EnumerateGlobalMap.Boundary.excluded_early_exit

end JsProof.Test262.EnumerateGlobalMap.Boundary
