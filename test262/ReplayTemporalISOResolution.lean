import ReplayBasis
import Test262TemporalISOResolution

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalISOResolutionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalISOResolution.lexAll body | throwError "unsupported temporalISOResolution token"
  let some p := TemporalISOResolution.parse ts | throwError "unsupported temporalISOResolution program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
