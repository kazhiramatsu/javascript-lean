import ReplayBasis
import Test262ErmLoop

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "ermLoop%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErmLoop.lex body | throwError "unsupported ErmLoop token"
  let some p := ErmLoop.parse ts | throwError "invalid ErmLoop test syntax"
  return Lean.toExpr (ts,p)
