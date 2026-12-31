import ReplayBasis
import Test262IntlPluralData

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlPluralDataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlPluralData.lexAll body | throwError "unsupported intlPluralData token"
  let some p := IntlPluralData.parse ts | throwError "unsupported intlPluralData script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
