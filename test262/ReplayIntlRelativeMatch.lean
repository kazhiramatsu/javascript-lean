import ReplayBasis
import Test262IntlRelativeMatch

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlRelativeMatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlRelativeMatch.lexAll body | throwError "unsupported intlRelativeMatch token"
  let some p := IntlRelativeMatch.parse ts | throwError "unsupported intlRelativeMatch script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
