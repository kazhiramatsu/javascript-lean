import ReplayBasis
import Test262IntlInvalidOptions

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlInvalidOptionsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlInvalidOptions.lexAll body | throwError "unsupported intlInvalidOptions token"
  let some p := IntlInvalidOptions.parse ts | throwError "unsupported intlInvalidOptions script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
