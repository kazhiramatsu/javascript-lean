import Test262EntryArray
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EntryArray.Compare

private def observedArray (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← EntryArray.parse ts
  return EntryArray.checkWith .both .compare p

theorem early_name : observedArray r#"var batch=[['r',1],['s',2],['r',3],];var bag=Object.fromEntries(batch);assert.compareArray(Object.getOwnPropertyNames(bag),['r','s']);"# = some true := by kernel_rfl
theorem array_name : observedArray r#"var bag=Object.fromEntries([['8','x'],['2','y'],['01','z']]);assert.compareArray(Object.getOwnPropertyNames(bag),['2','8','01']);"# = some true := by kernel_rfl
theorem late_name : observedArray r#"var bag=Object.fromEntries([['r',1],['s',2],['r',3]]);assert.compareArray(Object.getOwnPropertyNames(bag),['s','r']);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EntryArray.Compare.early_name
#print axioms JsProof.Test262.EntryArray.Compare.array_name
#print axioms JsProof.Test262.EntryArray.Compare.late_name
end JsProof.Test262.EntryArray.Compare
