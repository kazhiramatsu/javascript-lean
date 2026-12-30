import ReplayBasis
import Test262TemporalDayEdge

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDayEdgeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDayEdge.lexAll body | throwError "unsupported temporalDayEdge token"
  let some p := TemporalDayEdge.parse ts | throwError "unsupported temporalDayEdge program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
