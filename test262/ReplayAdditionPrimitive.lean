import ReplayBasis
import Test262AdditionPrimitive

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "additionPrimitive%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AdditionPrimitive.lex body | throwError "unsupported AdditionPrimitive token"
  let some p := AdditionPrimitive.parse ts | throwError "invalid AdditionPrimitive test syntax"
  return Lean.toExpr (ts,p)
