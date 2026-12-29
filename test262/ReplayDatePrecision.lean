import ReplayBasis
import Test262DatePrecision

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "datePrecisionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DatePrecision.lexAll body | throwError "unsupported Date floating evaluation script tokens"
  let some invocation := DatePrecision.parse tokens | throwError "unsupported Date floating evaluation script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
