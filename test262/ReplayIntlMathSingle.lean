import ReplayBasis
import Test262IntlMathSingle

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlMathSingleSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlMathSingle.lexAll body | throwError "unsupported intlMathSingle token"
  let some p := IntlMathSingle.parse ts | throwError "unsupported intlMathSingle script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
