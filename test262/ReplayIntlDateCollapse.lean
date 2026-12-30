import ReplayBasis
import Test262IntlDateCollapse

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDateCollapseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDateCollapse.lexAll body | throwError "unsupported intlDateCollapse token"
  let some p := IntlDateCollapse.parse ts | throwError "unsupported intlDateCollapse script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
