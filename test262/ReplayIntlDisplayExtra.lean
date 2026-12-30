import ReplayBasis
import Test262IntlDisplayExtra

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDisplayExtraSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDisplayExtra.lexAll body | throwError "unsupported intlDisplayExtra token"
  let some p := IntlDisplayExtra.parse ts | throwError "unsupported intlDisplayExtra script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
