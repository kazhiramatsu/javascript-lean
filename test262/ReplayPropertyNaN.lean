import ReplayBasis
import Test262PropertyNaN

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "propertyNaNSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := PropertyNaN.lexAll body | throwError "unsupported repeated NaN properties script tokens"
  let some invocation := PropertyNaN.parse tokens | throwError "unsupported repeated NaN properties script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
