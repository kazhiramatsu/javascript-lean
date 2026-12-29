import ReplayBasis
import Test262IteratorProposalForward

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalForwardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalForward.lexAll body | throwError "unsupported draft iterator Forward script tokens"
  let some invocation := IteratorProposalForward.parse tokens | throwError "unsupported draft iterator Forward script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
