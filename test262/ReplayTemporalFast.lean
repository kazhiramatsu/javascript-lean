import ReplayBasis
import Test262TemporalFast

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalFastSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalFast.lexAll body | throwError "unsupported temporalFast token"
  let some p := TemporalFast.parse ts | throwError "unsupported temporalFast program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
