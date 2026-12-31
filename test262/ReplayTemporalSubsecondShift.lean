import ReplayBasis
import Test262TemporalSubsecondShift

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalSubsecondShiftSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalSubsecondShift.lexAll body | throwError "unsupported temporalSubsecondShift token"
  let some p := TemporalSubsecondShift.parse ts | throwError "unsupported temporalSubsecondShift program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
