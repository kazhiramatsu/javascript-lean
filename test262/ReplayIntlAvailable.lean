import ReplayBasis
import Test262IntlAvailable

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlAvailableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlAvailable.lexAll body | throwError "unsupported intlAvailable token"
  let some p := IntlAvailable.parse ts | throwError "unsupported intlAvailable script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
