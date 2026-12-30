import ReplayBasis
import Test262IntlDigitCoercion

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDigitCoercionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDigitCoercion.lexAll body | throwError "unsupported intlDigitCoercion token"
  let some p := IntlDigitCoercion.parse ts | throwError "unsupported intlDigitCoercion script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
