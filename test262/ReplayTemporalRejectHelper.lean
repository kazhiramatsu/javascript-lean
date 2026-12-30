import ReplayBasis
import Test262TemporalRejectHelper

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalRejectHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRejectHelper.lexAll body | throwError "unsupported temporalRejectHelper token"
  let some p := TemporalRejectHelper.parse ts | throwError "unsupported temporalRejectHelper program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
