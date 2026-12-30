import ReplayBasis
import Test262IntlDisplayErrors

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDisplayErrorsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDisplayErrors.lexAll body | throwError "unsupported intlDisplayErrors token"
  let some p := IntlDisplayErrors.parse ts | throwError "unsupported intlDisplayErrors script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
