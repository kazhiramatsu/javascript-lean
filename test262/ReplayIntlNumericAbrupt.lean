import ReplayBasis
import Test262IntlNumericAbrupt

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlNumericAbruptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlNumericAbrupt.lexAll body | throwError "unsupported intlNumericAbrupt token"
  let some p := IntlNumericAbrupt.parse ts | throwError "unsupported intlNumericAbrupt script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
