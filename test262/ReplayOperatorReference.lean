import ReplayBasis
import Test262OperatorReference

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "operatorReference%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := OperatorReference.lex body | throwError "unsupported OperatorReference token"
  let some p := OperatorReference.parse ts | throwError "invalid OperatorReference test syntax"
  return Lean.toExpr (ts,p)
