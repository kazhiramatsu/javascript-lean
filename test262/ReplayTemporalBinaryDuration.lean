import ReplayBasis
import Test262TemporalBinaryDuration

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalBinaryDurationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalBinaryDuration.lexAll body | throwError "unsupported temporalBinaryDuration token"
  let some p := TemporalBinaryDuration.parse ts | throwError "unsupported temporalBinaryDuration program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
