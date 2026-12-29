import ReplayBasis
import Test262IteratorProposalClosing

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalClosingSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalClosing.lexAll body | throwError "unsupported draft iterator Closing script tokens"
  let some invocation := IteratorProposalClosing.parse tokens | throwError "unsupported draft iterator Closing script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
