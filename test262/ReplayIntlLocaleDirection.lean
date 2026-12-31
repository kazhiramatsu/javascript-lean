import ReplayBasis
import Test262IntlLocaleDirection

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlLocaleDirectionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlLocaleDirection.lexAll body | throwError "unsupported intlLocaleDirection token"
  let some p := IntlLocaleDirection.parse ts | throwError "unsupported intlLocaleDirection script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
