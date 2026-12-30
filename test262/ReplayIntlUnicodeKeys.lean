import ReplayBasis
import Test262IntlUnicodeKeys

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlUnicodeKeysSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlUnicodeKeys.lexAll body | throwError "unsupported intlUnicodeKeys token"
  let some p := IntlUnicodeKeys.parse ts | throwError "unsupported intlUnicodeKeys script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
