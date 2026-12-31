import ReplayBasis
import Test262TemporalDurationExcess

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDurationExcessSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDurationExcess.lexAll body | throwError "unsupported temporalDurationExcess token"
  let some p := TemporalDurationExcess.parse ts | throwError "unsupported temporalDurationExcess program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
