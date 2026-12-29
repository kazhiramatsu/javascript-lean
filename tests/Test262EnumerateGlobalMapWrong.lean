import Test262EnumerateGlobalMap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateGlobalMap.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateGlobalMap.lexAll s | none
  let c ← EnumerateGlobalMap.parse ts
  return EnumerateGlobalMap.check c

theorem absent_label : checked r#"var observed = Object.getOwnPropertyNames(this); var targets = ["Map","JSON","NoSuchBuiltIn_559","Date","parseInt"]; var seen = {}; for(var n in observed){seen[observed[n]]=true;} for(var j in targets){assert(seen[targets[j]],"observed");}"# = some false := by kernel_rfl
theorem misspelled : checked r#"var observed = Object.getOwnPropertyNames(this); var targets = ["Map","JSON","Date","Date","parseIntegers_559"]; var seen = {}; for(var n in observed){seen[observed[n]]=true;} for(var j in targets){assert(seen[targets[j]],"observed");}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateGlobalMap.Wrong.absent_label
#print axioms JsProof.Test262.EnumerateGlobalMap.Wrong.misspelled

end JsProof.Test262.EnumerateGlobalMap.Wrong
