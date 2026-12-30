import ReplayBasis
import Test262IntlDateStyle

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDateStyleSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDateStyle.lexAll body | throwError "unsupported intlDateStyle token"
  let some p := IntlDateStyle.parse ts | throwError "unsupported intlDateStyle script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
