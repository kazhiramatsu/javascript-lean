import ReplayBasis
import JModelArrayIndexObserve
import Test262ArrayHiddenIndex

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "arrayHiddenIndexSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ArrayHiddenIndex.lexAll body | throwError "unsupported array hidden index script tokens"
  let some invocation := ArrayHiddenIndex.parse tokens | throwError "unsupported array hidden index script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
