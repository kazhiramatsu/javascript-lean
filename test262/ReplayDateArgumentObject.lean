import ReplayBasis
import Test262DateArgumentObject

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateArgumentObjectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateArgumentObject.lexAll body | throwError "unsupported Date object result script tokens"
  let some invocation := DateArgumentObject.parse tokens | throwError "unsupported Date object result script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
