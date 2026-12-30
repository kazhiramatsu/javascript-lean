import ReplayBasis
import Test262IntlDurationZero

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDurationZeroSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDurationZero.lexAll body | throwError "unsupported intlDurationZero token"
  let some p := IntlDurationZero.parse ts | throwError "unsupported intlDurationZero script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
