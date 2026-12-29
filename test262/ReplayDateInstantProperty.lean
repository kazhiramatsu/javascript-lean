import ReplayBasis
import Test262DateInstantProperty

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateInstantPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateInstantProperty.lexAll body | throwError "unsupported Date instant property script tokens"
  let some invocation := DateInstantProperty.parse tokens | throwError "unsupported Date instant property script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
