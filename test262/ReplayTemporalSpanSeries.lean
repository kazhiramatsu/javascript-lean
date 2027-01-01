import ReplayBasis
import Test262TemporalSpanSeries
import FlowTemporalSpanSeriesFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalSpanSeriesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalSpanSeries.lexAll body | throwError "unsupported temporalSpanSeries token"
  let some p := TemporalSpanSeries.parse ts | throwError "unsupported temporalSpanSeries program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
