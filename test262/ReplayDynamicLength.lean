import ReplayBasis
import Test262DynamicLength

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dynamicLengthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DynamicLength.lexAll body | throwError "unsupported dynamic function property script tokens"
  let some invocation := DynamicLength.parse tokens | throwError "unsupported dynamic function property script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
