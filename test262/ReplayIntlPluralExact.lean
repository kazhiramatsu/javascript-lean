import ReplayBasis
import Test262IntlPluralExact

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlPluralSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlPluralExact.lexAll body | throwError "unsupported intlPlural token"
  let some p := IntlPluralExact.parse ts | throwError "unsupported intlPlural script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
