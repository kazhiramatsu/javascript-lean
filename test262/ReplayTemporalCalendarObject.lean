import ReplayBasis
import Test262TemporalCalendarObject

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalCalendarObjectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalCalendarObject.lexAll body | throwError "unsupported temporalCalendarObject token"
  let some p := TemporalCalendarObject.parse ts | throwError "unsupported temporalCalendarObject program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
