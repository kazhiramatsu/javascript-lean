import ReplayBasis
import Test262IntlEmptyOptions

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlEmptyOptionsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlEmptyOptions.lexAll body | throwError "unsupported intlEmptyOptions token"
  let some p := IntlEmptyOptions.parse ts | throwError "unsupported intlEmptyOptions script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
