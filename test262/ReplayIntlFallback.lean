import ReplayBasis
import Test262IntlFallback

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlFallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlFallback.lexAll body | throwError "unsupported intlFallback token"
  let some p := IntlFallback.parse ts | throwError "unsupported intlFallback script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
