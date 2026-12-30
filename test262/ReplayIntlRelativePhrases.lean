import ReplayBasis
import Test262IntlRelativePhrases

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlRelativePhrasesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlRelativePhrases.lexAll body | throwError "unsupported intlRelativePhrases token"
  let some p := IntlRelativePhrases.parse ts | throwError "unsupported intlRelativePhrases script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
