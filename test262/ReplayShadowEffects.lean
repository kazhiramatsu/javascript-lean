import ReplayBasis
import Test262ShadowEffects

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "shadowEffects%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ShadowEffects.lex body | throwError "unsupported ShadowEffects token"
  let some p := ShadowEffects.parse ts | throwError "invalid ShadowEffects test syntax"
  return Lean.toExpr (ts,p)
