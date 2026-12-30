import ReplayBasis
import Test262IntlPrototypeTaint

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlPrototypeTaintSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlPrototypeTaint.lexAll body | throwError "unsupported intlPrototypeTaint token"
  let some p := IntlPrototypeTaint.parse ts | throwError "unsupported intlPrototypeTaint script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
