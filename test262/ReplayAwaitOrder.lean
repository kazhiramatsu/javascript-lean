import ReplayBasis
import Test262AwaitOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "awaitOrder%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AwaitOrder.lex body | throwError "unsupported AwaitOrder token"
  let some p := AwaitOrder.parse ts | throwError "invalid AwaitOrder test syntax"
  return Lean.toExpr (ts,p)
