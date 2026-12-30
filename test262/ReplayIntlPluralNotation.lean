import ReplayBasis
import Test262IntlPluralNotation

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlPluralNotationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlPluralNotation.lexAll body | throwError "unsupported intlPluralNotation token"
  let some p := IntlPluralNotation.parse ts | throwError "unsupported intlPluralNotation script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
