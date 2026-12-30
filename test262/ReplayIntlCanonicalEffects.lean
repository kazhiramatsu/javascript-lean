import ReplayBasis
import Test262IntlCanonicalEffects

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlCanonicalEffectsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlCanonicalEffects.lexAll body | throwError "unsupported intlCanonicalEffects token"
  let some p := IntlCanonicalEffects.parse ts | throwError "unsupported intlCanonicalEffects script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
