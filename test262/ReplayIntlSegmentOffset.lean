import ReplayBasis
import Test262IntlSegmentOffset

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlSegmentOffsetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlSegmentOffset.lexAll body | throwError "unsupported intlSegmentOffset token"
  let some p := IntlSegmentOffset.parse ts | throwError "unsupported intlSegmentOffset script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
