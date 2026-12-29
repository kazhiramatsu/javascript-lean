import ReplayBasis
import Test262TemporalDurationInfinity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDurationInfinitySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDurationInfinity.lexAll body | throwError "unsupported temporalDurationInfinity token"
  let some p := TemporalDurationInfinity.parse ts | throwError "unsupported temporalDurationInfinity program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
