import ReplayBasis
import Test262IteratorProposalInterleave

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalInterleaveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalInterleave.lexAll body | throwError "unsupported draft iterator Interleave script tokens"
  let some invocation := IteratorProposalInterleave.parse tokens | throwError "unsupported draft iterator Interleave script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
