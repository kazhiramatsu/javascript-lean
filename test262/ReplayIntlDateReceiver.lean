import ReplayBasis
import Test262IntlDateReceiver

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDateReceiverSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDateReceiver.lexAll body | throwError "unsupported intlDateReceiver token"
  let some p := IntlDateReceiver.parse ts | throwError "unsupported intlDateReceiver script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
