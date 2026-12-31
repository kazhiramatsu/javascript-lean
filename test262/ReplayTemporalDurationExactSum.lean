import ReplayBasis
import Test262TemporalDurationExactSum

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDurationExactSumSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDurationExactSum.lexAll body | throwError "unsupported temporalDurationExactSum token"
  let some p := TemporalDurationExactSum.parse ts | throwError "unsupported temporalDurationExactSum program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
