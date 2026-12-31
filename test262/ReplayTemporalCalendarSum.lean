import ReplayBasis
import Test262TemporalCalendarSum

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalCalendarSumSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalCalendarSum.lexAll body | throwError "unsupported temporalCalendarSum token"
  let some p := TemporalCalendarSum.parse ts | throwError "unsupported temporalCalendarSum program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
