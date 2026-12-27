import Test262CallbackBranch
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BranchScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem noGuard : accepted "function callbackfn(){return true;}[1].some(callbackfn);" = false := by kernel_rfl

theorem missingClose : accepted "function callbackfn(x){if(x){return true;}" = false := by kernel_rfl

theorem danglingElse : accepted "function callbackfn(x){if(x)return true;else else return false;}" = false := by kernel_rfl

theorem withoutParens : accepted "function callbackfn(x){if x return false;}" = false := by kernel_rfl

theorem noBody : accepted "function callbackfn(x){if(x)}" = false := by kernel_rfl

theorem lateStatement : accepted "function callbackfn(x){if(x){return true;called++;}}" = false := by kernel_rfl

theorem assignmentCondition : accepted "function callbackfn(x){if(x=1)return true;}" = false := by kernel_rfl

theorem unknownEffect : accepted "function callbackfn(x){if(x)unknown();}" = false := by kernel_rfl

theorem unknownDeadArm : accepted "function callbackfn(x){if(true)return x;else unknown();}" = false := by kernel_rfl

theorem returnBoundary : accepted "function callbackfn(x){if(x)return\nfalse;}" = false := by kernel_rfl

theorem returnCommentBoundary : accepted "function callbackfn(x){if(x)return/*\n*/false;}" = false := by kernel_rfl

theorem throwBoundary : accepted "function callbackfn(x){if(x)throw\r\nnew TypeError();}" = false := by kernel_rfl

theorem shadowedIntrinsic : accepted "function callbackfn(Object){if(Object)return true;}" = false := by kernel_rfl

theorem duplicateParam : accepted "function callbackfn(x,x){if(x)return true;}" = false := by kernel_rfl

theorem ignoredSuffix : accepted "function callbackfn(x){if(x)return true;}assert.sameValue([1].every(callbackfn),true);unknown();" = false := by kernel_rfl

theorem conditionalBody : accepted "function callbackfn(x){if(x)return x?1:2;}" = false := by kernel_rfl

theorem nestedArrow : accepted "function callbackfn(x){if(x)return ()=>x;}" = false := by kernel_rfl

theorem scopeDeclaration : accepted "function callbackfn(x){if(x){var x=1;}}" = false := by kernel_rfl

end JsProof.Test262.BranchScripts.Boundary

#print axioms JsProof.Test262.BranchScripts.Boundary.noGuard
#print axioms JsProof.Test262.BranchScripts.Boundary.missingClose
#print axioms JsProof.Test262.BranchScripts.Boundary.danglingElse
#print axioms JsProof.Test262.BranchScripts.Boundary.withoutParens
#print axioms JsProof.Test262.BranchScripts.Boundary.noBody
#print axioms JsProof.Test262.BranchScripts.Boundary.lateStatement
#print axioms JsProof.Test262.BranchScripts.Boundary.assignmentCondition
#print axioms JsProof.Test262.BranchScripts.Boundary.unknownEffect
#print axioms JsProof.Test262.BranchScripts.Boundary.unknownDeadArm
#print axioms JsProof.Test262.BranchScripts.Boundary.returnBoundary
#print axioms JsProof.Test262.BranchScripts.Boundary.returnCommentBoundary
#print axioms JsProof.Test262.BranchScripts.Boundary.throwBoundary
#print axioms JsProof.Test262.BranchScripts.Boundary.shadowedIntrinsic
#print axioms JsProof.Test262.BranchScripts.Boundary.duplicateParam
#print axioms JsProof.Test262.BranchScripts.Boundary.ignoredSuffix
#print axioms JsProof.Test262.BranchScripts.Boundary.conditionalBody
#print axioms JsProof.Test262.BranchScripts.Boundary.nestedArrow
#print axioms JsProof.Test262.BranchScripts.Boundary.scopeDeclaration
