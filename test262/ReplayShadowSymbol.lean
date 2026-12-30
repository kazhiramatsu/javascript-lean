import ReplayBasis
import Test262ShadowSymbol

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "shadowSymbol%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ShadowSymbol.lex body | throwError "unsupported ShadowSymbol token"
  let some p := ShadowSymbol.parse ts | throwError "invalid ShadowSymbol test syntax"
  return Lean.toExpr (ts,p)
