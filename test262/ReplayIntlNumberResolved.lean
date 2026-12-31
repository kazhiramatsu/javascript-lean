import ReplayBasis
import Test262IntlNumberResolved

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlNumberResolvedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlNumberResolved.lexAll body | throwError "unsupported intlNumberResolved token"
  let some p := IntlNumberResolved.parse ts | throwError "unsupported intlNumberResolved script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
