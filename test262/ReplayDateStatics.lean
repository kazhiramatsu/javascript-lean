import ReplayBasis
import Test262DateStatics

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateStaticsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateStatics.lexAll body | throwError "unsupported Date constructor metadata script tokens"
  let some invocation := DateStatics.parse tokens | throwError "unsupported Date constructor metadata script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
