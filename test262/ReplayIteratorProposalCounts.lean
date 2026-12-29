import ReplayBasis
import Test262IteratorProposalCounts

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalCountsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalCounts.lexAll body | throwError "unsupported draft iterator Counts script tokens"
  let some invocation := IteratorProposalCounts.parse tokens | throwError "unsupported draft iterator Counts script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
