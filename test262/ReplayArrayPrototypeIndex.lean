import ReplayBasis
import JModelArrayIndexObserve
import Test262ArrayPrototypeIndex

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "arrayPrototypeIndexSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ArrayPrototypeIndex.lexAll body | throwError "unsupported array prototype index script tokens"
  let some invocation := ArrayPrototypeIndex.parse tokens | throwError "unsupported array prototype index script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
