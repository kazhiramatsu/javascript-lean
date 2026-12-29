import ReplayBasis
import Test262IteratorProposalSkipped

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalSkippedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalSkipped.lexAll body | throwError "unsupported draft iterator Skipped script tokens"
  let some invocation := IteratorProposalSkipped.parse tokens | throwError "unsupported draft iterator Skipped script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
