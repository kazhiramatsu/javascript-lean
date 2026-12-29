import ReplayBasis
import Test262IteratorProposalRetained

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalRetainedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalRetained.lexAll body | throwError "unsupported draft iterator Retained script tokens"
  let some invocation := IteratorProposalRetained.parse tokens | throwError "unsupported draft iterator Retained script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
