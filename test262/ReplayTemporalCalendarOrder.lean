import ReplayBasis
import Test262TemporalCalendarOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalCalendarOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalCalendarOrder.lexAll body | throwError "unsupported temporalCalendarOrder token"
  let some p := TemporalCalendarOrder.parse ts | throwError "unsupported temporalCalendarOrder program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
