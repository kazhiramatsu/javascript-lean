import ReplayBasis
import Test262TemporalShiftSeries
import FlowTemporalShiftSeriesFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalShiftSeriesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalShiftSeries.lexAll body | throwError "unsupported temporalShiftSeries token"
  let some p := TemporalShiftSeries.parse ts | throwError "unsupported temporalShiftSeries program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
