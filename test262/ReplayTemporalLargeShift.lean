import ReplayBasis
import Test262TemporalLargeShift

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalLargeShiftSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLargeShift.lexAll body | throwError "unsupported temporalLargeShift token"
  let some p := TemporalLargeShift.parse ts | throwError "unsupported temporalLargeShift program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
