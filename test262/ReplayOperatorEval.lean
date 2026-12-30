import ReplayBasis
import Test262OperatorEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "operatorEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := OperatorEval.lex body | throwError "unsupported OperatorEval token"
  let some p := OperatorEval.parse ts | throwError "invalid OperatorEval test syntax"
  return Lean.toExpr (ts,p)
