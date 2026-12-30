import ReplayBasis
import Test262IntlSegments

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlSegmentsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlSegments.lexAll body | throwError "unsupported intlSegments token"
  let some p := IntlSegments.parse ts | throwError "unsupported intlSegments script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
