import ReplayBasis
import Test262ShadowWrap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "shadowWrap%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ShadowWrap.lex body | throwError "unsupported ShadowWrap token"
  let some p := ShadowWrap.parse ts | throwError "invalid ShadowWrap test syntax"
  return Lean.toExpr (ts,p)
