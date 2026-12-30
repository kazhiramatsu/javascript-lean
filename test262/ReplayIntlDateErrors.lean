import ReplayBasis
import Test262IntlDateErrors

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDateErrorsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDateErrors.lexAll body | throwError "unsupported intlDateErrors token"
  let some p := IntlDateErrors.parse ts | throwError "unsupported intlDateErrors script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
