import ReplayBasis
import Test262IntlDateUpdate

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDateUpdateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDateUpdate.lexAll body | throwError "unsupported intlDateUpdate token"
  let some p := IntlDateUpdate.parse ts | throwError "unsupported intlDateUpdate script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
