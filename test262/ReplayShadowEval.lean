import ReplayBasis
import Test262ShadowEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "shadowEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ShadowEval.lex body | throwError "unsupported ShadowEval token"
  let some p := ShadowEval.parse ts | throwError "invalid ShadowEval test syntax"
  return Lean.toExpr (ts,p)
