import ReplayBasis
import Test262DatePatternZone

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "datePatternZoneSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DatePatternZone.lexAll body | throwError "unsupported Date timezone pattern script tokens"
  let some invocation := DatePatternZone.parse tokens | throwError "unsupported Date timezone pattern script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
