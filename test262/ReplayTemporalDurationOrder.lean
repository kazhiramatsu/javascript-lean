import ReplayBasis
import Test262TemporalDurationOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDurationOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDurationOrder.lexAll body | throwError "unsupported temporalDurationOrder token"
  let some p := TemporalDurationOrder.parse ts | throwError "unsupported temporalDurationOrder program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
