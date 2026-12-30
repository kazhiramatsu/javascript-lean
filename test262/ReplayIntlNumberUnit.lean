import ReplayBasis
import Test262IntlNumberUnit

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlNumberUnitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlNumberUnit.lexAll body | throwError "unsupported intlNumberUnit token"
  let some p := IntlNumberUnit.parse ts | throwError "unsupported intlNumberUnit script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
