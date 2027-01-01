import ReplayBasis
import Test262ComputedOrder
import FlowClassOrderFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "computedOrder%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ComputedOrder.lex body | throwError "unsupported ComputedOrder token"
  let some p := ComputedOrder.parse ts | throwError "invalid ComputedOrder test syntax"
  return Lean.toExpr (ts,p)
