import ReplayBasis
import Test262TemporalMonthBound

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalMonthBoundSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalMonthBound.lexAll body | throwError "unsupported temporalMonthBound token"
  let some p := TemporalMonthBound.parse ts | throwError "unsupported temporalMonthBound program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
