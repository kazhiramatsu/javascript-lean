import ReplayBasis
import Test262ShadowCatalogue

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "shadowCatalogue%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ShadowCatalogue.lex body | throwError "unsupported ShadowCatalogue token"
  let some p := ShadowCatalogue.parse ts | throwError "invalid ShadowCatalogue test syntax"
  return Lean.toExpr p
