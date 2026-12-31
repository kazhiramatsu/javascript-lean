import ReplayBasis
import Test262IntlPluralProperties

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlPluralPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlPluralProperties.lexAll body | throwError "unsupported intlPluralProperties token"
  let some p := IntlPluralProperties.parse ts | throwError "unsupported intlPluralProperties script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
