import ReplayBasis
import Test262TemporalRoundCoercion

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalRoundCoercionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRoundCoercion.lexAll body | throwError "unsupported temporalRoundCoercion token"
  let some p := TemporalRoundCoercion.parse ts | throwError "unsupported temporalRoundCoercion program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
