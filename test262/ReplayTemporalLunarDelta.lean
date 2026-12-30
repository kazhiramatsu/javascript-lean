import ReplayBasis
import Test262TemporalLunarDelta

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalLunarDeltaSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLunarDelta.lexAll body | throwError "unsupported temporalLunarDelta token"
  let some p := TemporalLunarDelta.parse ts | throwError "unsupported temporalLunarDelta program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
