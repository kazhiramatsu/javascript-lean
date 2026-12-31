import ReplayBasis
import Test262IntlSystemDigits

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlSystemDigitsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlSystemDigits.lexAll body | throwError "unsupported intlSystemDigits token"
  let some p := IntlSystemDigits.parse ts | throwError "unsupported intlSystemDigits script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
