import ReplayBasis
import Test262IntlSubclass

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlSubclassSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlSubclass.lexAll body | throwError "unsupported intlSubclass token"
  let some p := IntlSubclass.parse ts | throwError "unsupported intlSubclass script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
