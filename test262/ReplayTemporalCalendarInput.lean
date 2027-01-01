import ReplayBasis
import Test262TemporalCalendarInput
import FlowTemporalCalendarInputFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalCalendarInputSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalCalendarInput.lexAll body | throwError "unsupported temporalCalendarInput token"
  let some p := TemporalCalendarInput.parse ts | throwError "unsupported temporalCalendarInput program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
