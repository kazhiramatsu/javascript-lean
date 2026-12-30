import ReplayBasis
import Test262IntlDurationReject

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDurationRejectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDurationReject.lexAll body | throwError "unsupported intlDurationReject token"
  let some p := IntlDurationReject.parse ts | throwError "unsupported intlDurationReject script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
