import ReplayBasis
import Test262IntlMathRange

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlMathRangeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlMathRange.lexAll body | throwError "unsupported intlMathRange token"
  let some p := IntlMathRange.parse ts | throwError "unsupported intlMathRange script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
