import ReplayBasis
import Test262IntlDurationPattern

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDurationPatternSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDurationPattern.lexAll body | throwError "unsupported intlDurationPattern token"
  let some p := IntlDurationPattern.parse ts | throwError "unsupported intlDurationPattern script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
