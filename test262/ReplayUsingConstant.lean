import ReplayBasis
import Test262UsingConstant

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "usingConstantSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UsingConstant.lexAll body | throwError "unsupported usingConstant token"
  let some p := UsingConstant.parse ts | throwError "unsupported usingConstant script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
