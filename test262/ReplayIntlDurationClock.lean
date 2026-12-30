import ReplayBasis
import Test262IntlDurationClock

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDurationClockSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDurationClock.lexAll body | throwError "unsupported intlDurationClock token"
  let some p := IntlDurationClock.parse ts | throwError "unsupported intlDurationClock script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
