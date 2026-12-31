import ReplayBasis
import Test262IntlCollatorData

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlCollatorDataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlCollatorData.lexAll body | throwError "unsupported intlCollatorData token"
  let some p := IntlCollatorData.parse ts | throwError "unsupported intlCollatorData script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
