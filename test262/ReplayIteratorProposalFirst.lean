import ReplayBasis
import Test262IteratorProposalFirst

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalFirstSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalFirst.lexAll body | throwError "unsupported draft iterator First script tokens"
  let some invocation := IteratorProposalFirst.parse tokens | throwError "unsupported draft iterator First script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
