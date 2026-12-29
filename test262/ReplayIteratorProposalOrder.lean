import ReplayBasis
import Test262IteratorProposalOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalOrder.lexAll body | throwError "unsupported draft iterator Order script tokens"
  let some invocation := IteratorProposalOrder.parse tokens | throwError "unsupported draft iterator Order script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
