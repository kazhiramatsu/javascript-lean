import ReplayBasis
import Test262IteratorProposalReenter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalReenterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalReenter.lexAll body | throwError "unsupported draft iterator Reenter script tokens"
  let some invocation := IteratorProposalReenter.parse tokens | throwError "unsupported draft iterator Reenter script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
