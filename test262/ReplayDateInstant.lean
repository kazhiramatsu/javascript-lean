import ReplayBasis
import Test262DateInstant

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateInstantSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateInstant.lexAll body | throwError "unsupported Date to Temporal instant script tokens"
  let some invocation := DateInstant.parse tokens | throwError "unsupported Date to Temporal instant script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
