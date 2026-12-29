import ReplayBasis
import Test262GlobalLockedShadow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "globalLockedShadowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := GlobalLockedShadow.lexAll body | throwError "unsupported global locked shadow script tokens"
  let some invocation := GlobalLockedShadow.parse tokens | throwError "unsupported global locked shadow script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
