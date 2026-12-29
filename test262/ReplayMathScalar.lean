import ReplayBasis
import Test262MathScalar

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "mathScalar%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MathScalar.lex body | throwError "unsupported MathScalar token"
  let some p := MathScalar.parse ts | throwError "invalid MathScalar test syntax"
  return Lean.toExpr (ts,p)
