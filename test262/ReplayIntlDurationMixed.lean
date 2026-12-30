import ReplayBasis
import Test262IntlDurationMixed

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDurationMixedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDurationMixed.lexAll body | throwError "unsupported intlDurationMixed token"
  let some p := IntlDurationMixed.parse ts | throwError "unsupported intlDurationMixed script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
