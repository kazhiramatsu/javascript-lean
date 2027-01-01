import ReplayBasis
import Test262IntrinsicPresence
import FlowIntrinsicPresenceFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "intrinsicPresenceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IntrinsicPresence.lexAll body | throwError "unsupported intrinsic presence script tokens"
  let some invocation := IntrinsicPresence.parse tokens | throwError "unsupported intrinsic presence script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
