import ReplayBasis
import Test262IntlOptionBox

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlOptionBoxSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlOptionBox.lexAll body | throwError "unsupported intlOptionBox token"
  let some p := IntlOptionBox.parse ts | throwError "unsupported intlOptionBox script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
