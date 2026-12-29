import Test262EnumerateGlobalMap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateGlobalMap.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateGlobalMap.lexAll s | none
  let c ← EnumerateGlobalMap.parse ts
  return EnumerateGlobalMap.check c

theorem duplicate_label : checked r#"var observed = Object.getOwnPropertyNames(this); var targets = ["Map","JSON","Date","Date","parseInt"]; var seen = {}; for(var n in observed){seen[observed[n]]=true;} for(var j in targets){assert(seen[targets[j]],"observed");}"# = some true := by kernel_rfl
theorem globals : checked r#"var observed = Object.getOwnPropertyNames(this); var targets = ["Reflect","undefined","Infinity","encodeURI"]; var seen = {}; for(var n in observed){seen[observed[n]]=true;} for(var j in targets){assert(seen[targets[j]],"observed");}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EnumerateGlobalMap.Ordinary.duplicate_label
#print axioms JsProof.Test262.EnumerateGlobalMap.Ordinary.globals

end JsProof.Test262.EnumerateGlobalMap.Ordinary
