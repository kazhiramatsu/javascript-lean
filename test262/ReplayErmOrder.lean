import ReplayBasis
import Test262ErmOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "ermOrder%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErmOrder.lex body | throwError "unsupported ErmOrder token"
  let some p := ErmOrder.parse ts | throwError "invalid ErmOrder test syntax"
  return Lean.toExpr (ts,p)
