import ReplayBasis
import Test262IntlFirstDay

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlFirstDaySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlFirstDay.lexAll body | throwError "unsupported intlFirstDay token"
  let some p := IntlFirstDay.parse ts | throwError "unsupported intlFirstDay script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
