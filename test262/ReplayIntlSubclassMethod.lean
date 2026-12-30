import ReplayBasis
import Test262IntlSubclassMethod

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlSubclassMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlSubclassMethod.lexAll body | throwError "unsupported intlSubclassMethod token"
  let some p := IntlSubclassMethod.parse ts | throwError "unsupported intlSubclassMethod script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
