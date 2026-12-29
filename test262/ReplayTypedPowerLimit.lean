import ReplayBasis
import Test262TypedPowerLimit

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedPowerLimitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedPowerLimit.lexAll body | throwError "unsupported typedPowerLimit token"
  let some p := TypedPowerLimit.parse ts | throwError "unsupported typedPowerLimit script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
