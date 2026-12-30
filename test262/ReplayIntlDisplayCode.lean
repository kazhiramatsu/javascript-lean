import ReplayBasis
import Test262IntlDisplayCode

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDisplayCodeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDisplayCode.lexAll body | throwError "unsupported intlDisplayCode token"
  let some p := IntlDisplayCode.parse ts | throwError "unsupported intlDisplayCode script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
