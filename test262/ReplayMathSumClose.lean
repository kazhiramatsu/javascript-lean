import ReplayBasis
import Test262MathSumClose

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "mathSumClose%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MathSumClose.lex body | throwError "unsupported MathSumClose token"
  let some p := MathSumClose.parse ts | throwError "invalid MathSumClose test syntax"
  return Lean.toExpr (ts,p)
