import ReplayBasis
import Test262ShadowBase

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "shadowBase%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ShadowBase.lex body | throwError "unsupported ShadowBase token"
  let some p := ShadowBase.parse ts | throwError "invalid ShadowBase test syntax"
  return Lean.toExpr (ts,p)
