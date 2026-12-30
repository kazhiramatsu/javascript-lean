import ReplayBasis
import Test262IntlCanonicalReturn

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlCanonicalReturnSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlCanonicalReturn.lexAll body | throwError "unsupported intlCanonicalReturn token"
  let some p := IntlCanonicalReturn.parse ts | throwError "unsupported intlCanonicalReturn script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
