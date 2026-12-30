import ReplayBasis
import Test262IntlConversion

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlConversionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlConversion.lexAll body | throwError "unsupported intlConversion token"
  let some p := IntlConversion.parse ts | throwError "unsupported intlConversion script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
