import ReplayBasis
import Test262IntlModeAbrupt

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlModeAbruptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlModeAbrupt.lexAll body | throwError "unsupported intlModeAbrupt token"
  let some p := IntlModeAbrupt.parse ts | throwError "unsupported intlModeAbrupt script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
