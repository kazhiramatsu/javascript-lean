import ReplayBasis
import Test262IntlDurationTemporal

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDurationTemporalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDurationTemporal.lexAll body | throwError "unsupported intlDurationTemporal token"
  let some p := IntlDurationTemporal.parse ts | throwError "unsupported intlDurationTemporal script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
