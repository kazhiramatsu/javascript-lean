import ReplayBasis
import Test262TemporalCalendarClock

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalCalendarClockSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalCalendarClock.lexAll body | throwError "unsupported temporalCalendarClock token"
  let some p := TemporalCalendarClock.parse ts | throwError "unsupported temporalCalendarClock program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
