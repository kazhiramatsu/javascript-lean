import ReplayBasis
import Test262TemporalDurationReject
import FlowTemporalDurationRejectFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDurationRejectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDurationReject.lexAll body | throwError "unsupported temporalDurationReject token"
  let some p := TemporalDurationReject.parse ts | throwError "unsupported temporalDurationReject program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
