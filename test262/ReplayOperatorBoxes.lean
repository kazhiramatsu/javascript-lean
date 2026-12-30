import ReplayBasis
import Test262OperatorBoxes

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "operatorBoxes%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := OperatorBoxes.lex body | throwError "unsupported OperatorBoxes token"
  let some p := OperatorBoxes.parse ts | throwError "invalid OperatorBoxes test syntax"
  return Lean.toExpr (ts,p)
