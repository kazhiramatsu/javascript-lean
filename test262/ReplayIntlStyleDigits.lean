import ReplayBasis
import Test262IntlStyleDigits

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlStyleDigitsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlStyleDigits.lexAll body | throwError "unsupported intlStyleDigits token"
  let some p := IntlStyleDigits.parse ts | throwError "unsupported intlStyleDigits script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
