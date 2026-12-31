import ReplayBasis
import Test262TemporalDurationPeak

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDurationPeakSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDurationPeak.lexAll body | throwError "unsupported temporalDurationPeak token"
  let some p := TemporalDurationPeak.parse ts | throwError "unsupported temporalDurationPeak program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
