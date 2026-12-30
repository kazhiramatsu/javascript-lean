import ReplayBasis
import Test262ShadowRoute

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "shadowRoute%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ShadowRoute.lex body | throwError "unsupported ShadowRoute token"
  let some p := ShadowRoute.parse ts | throwError "invalid ShadowRoute test syntax"
  return Lean.toExpr (ts,p)
