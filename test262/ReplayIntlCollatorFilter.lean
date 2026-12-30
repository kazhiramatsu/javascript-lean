import ReplayBasis
import Test262IntlCollatorFilter

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlCollatorFilterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlCollatorFilter.lexAll body | throwError "unsupported intlCollatorFilter token"
  let some p := IntlCollatorFilter.parse ts | throwError "unsupported intlCollatorFilter script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
