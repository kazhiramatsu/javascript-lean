import ReplayBasis
import Test262IntlLocaleGetterOrder

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlLocaleGetterOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlLocaleGetterOrder.lexAll body | throwError "unsupported intlLocaleGetterOrder token"
  let some p := IntlLocaleGetterOrder.parse ts | throwError "unsupported intlLocaleGetterOrder script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
