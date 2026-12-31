import ReplayBasis
import Test262IntlPlainNumber

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlPlainNumberSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlPlainNumber.lexAll body | throwError "unsupported intlPlainNumber token"
  let some p := IntlPlainNumber.parse ts | throwError "unsupported intlPlainNumber script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
