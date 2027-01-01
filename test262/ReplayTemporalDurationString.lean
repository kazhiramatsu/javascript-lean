import ReplayBasis
import Test262TemporalDurationGraph
import FlowTemporalDurationStringFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDurationStringSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDurationString.lexAll body | throwError "unsupported temporalDurationString token"
  let some p := TemporalDurationString.parse ts | throwError "unsupported temporalDurationString program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
