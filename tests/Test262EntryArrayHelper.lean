import Test262EntryArray
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EntryArray.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← EntryArray.parse ts
  return EntryArray.check m helper p

theorem all_flags : checked .both true r#"var table=Object.fromEntries([['item',3]]);verifyProperty(table,'item',{writable:true,configurable:true,enumerable:true,});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EntryArray.Helper.all_flags
end JsProof.Test262.EntryArray.Helper
