import ReplayBasis
import Test262SmSuperOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperOrder%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperOrder.lex body | throwError "unsupported SmSuperOrder token"
  let some p := SmSuperOrder.parse ts | throwError "invalid SmSuperOrder test syntax"
  return Lean.toExpr (ts,p)
