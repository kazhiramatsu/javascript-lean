import ReplayBasis
import Test262ShadowCall

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "shadowCall%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ShadowCall.lex body | throwError "unsupported ShadowCall token"
  let some p := ShadowCall.parse ts | throwError "invalid ShadowCall test syntax"
  return Lean.toExpr (ts,p)
