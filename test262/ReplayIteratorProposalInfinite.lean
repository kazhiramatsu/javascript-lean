import ReplayBasis
import Test262IteratorProposalInfinite

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalInfiniteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalInfinite.lexAll body | throwError "unsupported draft iterator Infinite script tokens"
  let some invocation := IteratorProposalInfinite.parse tokens | throwError "unsupported draft iterator Infinite script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
