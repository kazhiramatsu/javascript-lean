import Test262EntryArray
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EntryArray.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (EntryArray.parse ts).isSome

theorem excluded_alias : admitted r#"var cells=[];var cells=Object.fromEntries(cells);assert.sameValue(Object.keys(cells).length,0);"# = false := by kernel_rfl
theorem excluded_ambient : admitted r#"var Object=Object.fromEntries([]);assert.sameValue(Object.getPrototypeOf(Object),Object.prototype);"# = false := by kernel_rfl
theorem excluded_name_change : admitted r#"var cells=[];var table=Object.fromEntries(other);assert.sameValue(Object.keys(table).length,0);"# = false := by kernel_rfl
theorem excluded_different_key : admitted r#"var token=Symbol();var fresh=Object.fromEntries([[stranger,3]]);assert.sameValue(fresh[token],3);"# = false := by kernel_rfl
theorem excluded_unseen : admitted r#"var fresh=Object.fromEntries([['x',2]]);assert.sameValue(other.x,2);"# = false := by kernel_rfl
theorem excluded_lost_return : admitted r#"var keyTag={[Symbol.toPrimitive]:function(kind){assert.sameValue(kind,'string');return
'x';}};var table=Object.fromEntries([[keyTag,7]]);assert.sameValue(table.x,7);"# = false := by kernel_rfl
theorem excluded_bad_helper : admitted r#"var data=Object.fromEntries([['x',7]]);verifyProperty(data,'x',{writable:true,writable:true});"# = false := by kernel_rfl
theorem excluded_inexact : admitted r#"var data=Object.fromEntries([['x',9007199254740993]]);assert.sameValue(data.x,9007199254740992);"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"var bag=Object.fromEntries([]);assert.sameValue(Object.keys(bag).length,0);bag.n=1;"# = false := by kernel_rfl

#print axioms JsProof.Test262.EntryArray.Boundary.excluded_alias
#print axioms JsProof.Test262.EntryArray.Boundary.excluded_ambient
#print axioms JsProof.Test262.EntryArray.Boundary.excluded_name_change
#print axioms JsProof.Test262.EntryArray.Boundary.excluded_different_key
#print axioms JsProof.Test262.EntryArray.Boundary.excluded_unseen
#print axioms JsProof.Test262.EntryArray.Boundary.excluded_lost_return
#print axioms JsProof.Test262.EntryArray.Boundary.excluded_bad_helper
#print axioms JsProof.Test262.EntryArray.Boundary.excluded_inexact
#print axioms JsProof.Test262.EntryArray.Boundary.excluded_suffix
end JsProof.Test262.EntryArray.Boundary
