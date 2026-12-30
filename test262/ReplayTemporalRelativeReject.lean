import ReplayBasis
import Test262TemporalRelativeReject

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalRelativeRejectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRelativeReject.lexAll body | throwError "unsupported temporalRelativeReject token"
  let some p := TemporalRelativeReject.parse ts | throwError "unsupported temporalRelativeReject program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
