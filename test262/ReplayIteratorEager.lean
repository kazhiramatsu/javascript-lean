import ReplayBasis
import Test262IteratorEager

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorEagerSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorEager.lexAll body | throwError "unsupported eager iterator fold script tokens"
  let some invocation := IteratorEager.parse tokens | throwError "unsupported eager iterator fold script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
