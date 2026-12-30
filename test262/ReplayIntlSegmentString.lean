import ReplayBasis
import Test262IntlSegmentString

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlSegmentStringSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlSegmentString.lexAll body | throwError "unsupported intlSegmentString token"
  let some p := IntlSegmentString.parse ts | throwError "unsupported intlSegmentString script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
