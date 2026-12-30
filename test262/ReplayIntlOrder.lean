import ReplayBasis
import Test262IntlOrder

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlOrder.lexAll body | throwError "unsupported intlOrder token"
  let some p := IntlOrder.parse ts | throwError "unsupported intlOrder script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
