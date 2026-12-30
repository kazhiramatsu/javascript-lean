import ReplayBasis
import Test262IntlOrderObserver

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlOrderObserverSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlOrderObserver.lexAll body | throwError "unsupported intlOrderObserver token"
  let some p := IntlOrderObserver.parse ts | throwError "unsupported intlOrderObserver script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
