import ReplayBasis
import Test262IntlDigitOptions

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDigitOptionsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDigitOptions.lexAll body | throwError "unsupported intlDigitOptions token"
  let some p := IntlDigitOptions.parse ts | throwError "unsupported intlDigitOptions script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
