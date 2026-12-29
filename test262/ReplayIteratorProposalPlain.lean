import ReplayBasis
import Test262IteratorProposalPlain

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalPlainSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalPlain.lexAll body | throwError "unsupported draft iterator Plain script tokens"
  let some invocation := IteratorProposalPlain.parse tokens | throwError "unsupported draft iterator Plain script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
