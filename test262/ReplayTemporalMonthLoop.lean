import ReplayBasis
import Test262TemporalMonthLoopCertificate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalMonthLoopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalMonthLoop.lexAll body | throwError "unsupported temporalMonthLoop token"
  let some p := TemporalMonthLoop.parse ts | throwError "unsupported temporalMonthLoop program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
