import ReplayBasis
import Test262TemporalCalendarMismatch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalCalendarMismatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalCalendarMismatch.lexAll body | throwError "unsupported temporalCalendarMismatch token"
  let some p := TemporalCalendarMismatch.parse ts | throwError "unsupported temporalCalendarMismatch program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
