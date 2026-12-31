import ReplayBasis
import Test262IntlPluralTaint

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlPluralTaintSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlPluralTaint.lexAll body | throwError "unsupported intlPluralTaint token"
  let some p := IntlPluralTaint.parse ts | throwError "unsupported intlPluralTaint script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
