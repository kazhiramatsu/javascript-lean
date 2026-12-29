import Test262Reflexivity
import Test262ArrayIntrinsicStage
import Test262ArrayIntrinsicRevoke

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayIntrinsic.Checks
open Objects Values




def accepts (tests : List Command) := verify ⟨tests⟩

example : accepts [.invoke (.literal (.primitive (.big (-4)))) (.same (Assignments.ascii "[object Object]")),
  .invoke (.proxy true) (.same (Assignments.ascii "[object Function]")),
  .invoke (.proxy false) (.same (Assignments.ascii "[object Object]"))] = true := by kernel_rfl
example : accepts [.edit (.json (Assignments.ascii "Bag")),
  .invoke .json (.same (Assignments.ascii "[object Bag]"))] = true := by kernel_rfl
example : accepts [.edit .throwing,.invoke .empty (.throws true)] = true := by kernel_rfl
example : accepts [.edit .throwing,.invoke .empty (.throws false)] = false := by kernel_rfl
example : accepts [.invoke (.proxy false) (.same (Assignments.ascii "[object Date]"))] =
  false := by kernel_rfl
example : accepts [.start,.invoke .managed (.throws false)] = false := by kernel_rfl
example : accepts [.start,.arm,.invoke .managed (.throws false)] = true := by kernel_rfl
example : accepts [.start,.arm,.invoke .managed (.throws false),.invoke .managed (.throws false)] =
  false := by kernel_rfl

example : (readPiece "assert.sameValue(Array.prototype.toString.call((function(){return\narguments;})()),'x');").isSome =
  false := by kernel_rfl
example : (readPiece "assert.sameValue(Array.prototype.toString.call(new Proxy(new Date,{})),'x');").isSome =
  true := by kernel_rfl
example : (readPiece "assert.sameValue(Array.prototype.toString.call({join:()=>0}),'x');").isSome =
  false := by kernel_rfl
example : (grouped [.remove,.action .start,.action .arm,.action .start]).isSome =
  false := by kernel_rfl

#print axioms JsProof.Test262.ArrayIntrinsic.entered
#print axioms JsProof.Test262.ArrayIntrinsic.revoked
#print axioms JsProof.Test262.ArrayIntrinsic.started
#print axioms JsProof.Test262.ArrayIntrinsic.forwarded
#print axioms JsProof.Test262.ArrayIntrinsic.trap_result
#print axioms JsProof.Test262.ArrayIntrinsic.revoked_during_get
#print axioms JsProof.Test262.ArrayIntrinsic.exact_reason
#print axioms JsProof.Test262.ArrayIntrinsic.invoked
#print axioms JsProof.Test262.ArrayIntrinsic.Staged.passBoth

end JsProof.Test262.ArrayIntrinsic.Checks
