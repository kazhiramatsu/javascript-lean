import ReplayBasis
import Test262IntlDateZoned

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDateZonedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDateZoned.lexAll body | throwError "unsupported intlDateZoned token"
  let some p := IntlDateZoned.parse ts | throwError "unsupported intlDateZoned script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
