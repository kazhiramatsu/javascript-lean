import ReplayBasis
import Test262DateCoercion

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateCoercionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateCoercion.lexAll body | throwError "unsupported Date primitive arguments script tokens"
  let some invocation := DateCoercion.parse tokens | throwError "unsupported Date primitive arguments script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
