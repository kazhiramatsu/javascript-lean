import ReplayBasis
import Test262OperatorBoxesDynamic

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "operatorBoxesDynamic%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := OperatorBoxesDynamic.lex body | throwError "unsupported OperatorBoxesDynamic token"
  let some p := OperatorBoxesDynamic.parse ts | throwError "invalid OperatorBoxesDynamic test syntax"
  return Lean.toExpr (ts,p)
