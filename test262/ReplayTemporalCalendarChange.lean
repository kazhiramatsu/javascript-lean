import ReplayBasis
import Test262TemporalCalendarChange

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalCalendarChangeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalCalendarChange.lexAll body | throwError "unsupported temporalCalendarChange token"
  let some p := TemporalCalendarChange.parse ts | throwError "unsupported temporalCalendarChange program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
