import ReplayBasis
import Test262CallOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "callOrder%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CallOrder.lex body | throwError "unsupported CallOrder token"
  let some p := CallOrder.parse ts | throwError "invalid CallOrder test syntax"
  return Lean.toExpr (ts,p)
