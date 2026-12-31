import ReplayBasis
import Test262ArgumentParamShadow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "argumentParamShadowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ArgumentParamShadow.lexAll body | throwError "unsupported argument parameter shadow script tokens"
  let some invocation := ArgumentParamShadow.parse tokens | throwError "unsupported argument parameter shadow script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
