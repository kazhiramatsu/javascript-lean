import ReplayBasis
import Test262IntlLanguageId

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlLanguageIdSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlLanguageId.lexAll body | throwError "unsupported intlLanguageId token"
  let some p := IntlLanguageId.parse ts | throwError "unsupported intlLanguageId script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
