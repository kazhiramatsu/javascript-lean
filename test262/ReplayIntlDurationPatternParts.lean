import ReplayBasis
import Test262IntlDurationPatternParts

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDurationPatternPartsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDurationPatternParts.lexAll body | throwError "unsupported intlDurationPatternParts token"
  let some p := IntlDurationPatternParts.parse ts | throwError "unsupported intlDurationPatternParts script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
