import ReplayBasis
import Test262TemporalDay

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDaySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDay.lexAll body | throwError "unsupported temporalDay token"
  let some p := TemporalDay.parse ts | throwError "unsupported temporalDay program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
