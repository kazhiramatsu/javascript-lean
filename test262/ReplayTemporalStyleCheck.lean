import ReplayBasis
import Test262TemporalStyleCheck

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalStyleCheckSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalStyleCheck.lexAll body | throwError "unsupported temporalStyleCheck token"
  let some p := TemporalStyleCheck.parse ts | throwError "unsupported temporalStyleCheck program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
