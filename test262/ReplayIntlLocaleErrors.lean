import ReplayBasis
import Test262IntlLocaleErrors

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlLocaleErrorsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlLocaleErrors.lexAll body | throwError "unsupported intlLocaleErrors token"
  let some p := IntlLocaleErrors.parse ts | throwError "unsupported intlLocaleErrors script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
