import ReplayBasis
import Test262IntlSignParts

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlSignPartsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlSignParts.lexAll body | throwError "unsupported intlSignParts token"
  let some p := IntlSignParts.parse ts | throwError "unsupported intlSignParts script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
