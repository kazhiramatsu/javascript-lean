import ReplayBasis
import Test262TemporalLunarReverse

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalLunarReverseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLunarReverse.lexAll body | throwError "unsupported temporalLunarReverse token"
  let some p := TemporalLunarReverse.parse ts | throwError "unsupported temporalLunarReverse program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
