import ReplayBasis
import Test262TemporalEpoch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalEpochSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalEpoch.lexAll body | throwError "unsupported temporalEpoch token"
  let some p := TemporalEpoch.parse ts | throwError "unsupported temporalEpoch program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
