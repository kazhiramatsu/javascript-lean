import ReplayBasis
import Test262IntlSupportedDefault

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlSupportedDefaultSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlSupportedDefault.lexAll body | throwError "unsupported intlSupportedDefault token"
  let some p := IntlSupportedDefault.parse ts | throwError "unsupported intlSupportedDefault script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
