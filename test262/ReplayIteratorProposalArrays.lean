import ReplayBasis
import Test262IteratorProposalArraySlices

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalArraysSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalArrays.lexAll body | throwError "unsupported draft iterator Arrays script tokens"
  let some invocation := IteratorProposalArrays.parse tokens | throwError "unsupported draft iterator Arrays script"
  let some marks := IteratorProposalArrays.Slices.suggest invocation | throwError "unsupported draft iterator array execution"
  return Lean.ShareCommon.shareCommon (Lean.toExpr ((tokens,invocation),marks))
