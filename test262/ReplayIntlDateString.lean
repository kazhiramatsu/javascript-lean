import ReplayBasis
import Test262IntlDateString

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDateStringSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDateString.lexAll body | throwError "unsupported intlDateString token"
  let some p := IntlDateString.parse ts | throwError "unsupported intlDateString script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
