import ReplayBasis
import JModelJSONCallbackFile
import Test262JSONCallback

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonCallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONCallback.lexAll body | throwError "unsupported JSON callback and circularity script tokens"
  let some invocation := JSONCallback.parse tokens | throwError "unsupported JSON callback and circularity script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
