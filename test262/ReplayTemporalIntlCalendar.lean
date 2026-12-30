import ReplayBasis
import Test262TemporalIntlCalendar

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalIntlCalendarSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalIntlCalendar.lexAll body | throwError "unsupported temporalIntlCalendar token"
  let some p := TemporalIntlCalendar.parse ts | throwError "unsupported temporalIntlCalendar program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
