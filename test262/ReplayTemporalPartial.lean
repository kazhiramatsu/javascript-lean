import ReplayBasis
import Test262TemporalPartial

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalPartialSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalPartial.lexAll body | throwError "unsupported temporalPartial token"
  let some p := TemporalPartial.parse ts | throwError "unsupported temporalPartial program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
