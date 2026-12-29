import ReplayBasis
import Test262IteratorProposalGroups

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalGroupsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalGroups.lexAll body | throwError "unsupported draft iterator Groups script tokens"
  let some invocation := IteratorProposalGroups.parse tokens | throwError "unsupported draft iterator Groups script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
