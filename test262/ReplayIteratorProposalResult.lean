import ReplayBasis
import Test262IteratorProposalResult

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalResultSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalResult.lexAll body | throwError "unsupported draft iterator Result script tokens"
  let some invocation := IteratorProposalResult.parse tokens | throwError "unsupported draft iterator Result script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
