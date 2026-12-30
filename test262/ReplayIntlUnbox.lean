import ReplayBasis
import Test262IntlUnbox

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlUnboxSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlUnbox.lexAll body | throwError "unsupported intlUnbox token"
  let some p := IntlUnbox.parse ts | throwError "unsupported intlUnbox script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
