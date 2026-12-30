import ReplayBasis
import Test262IntlLocaleOriginal

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlLocaleOriginalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlLocaleOriginal.lexAll body | throwError "unsupported intlLocaleOriginal token"
  let some p := IntlLocaleOriginal.parse ts | throwError "unsupported intlLocaleOriginal script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
