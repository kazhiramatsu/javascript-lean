import ReplayBasis
import Test262IntlDateKind

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDateKindSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDateKind.lexAll body | throwError "unsupported intlDateKind token"
  let some p := IntlDateKind.parse ts | throwError "unsupported intlDateKind script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
