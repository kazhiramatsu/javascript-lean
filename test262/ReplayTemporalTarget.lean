import ReplayBasis
import Test262TemporalTarget

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalTargetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalTarget.lexAll body | throwError "unsupported temporalTarget token"
  let some p := TemporalTarget.parse ts | throwError "unsupported temporalTarget program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
