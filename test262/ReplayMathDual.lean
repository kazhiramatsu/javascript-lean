import ReplayBasis
import Test262MathDual

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "mathDual%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MathDual.lex body | throwError "unsupported MathDual token"
  let some p := MathDual.parse ts | throwError "invalid MathDual test syntax"
  return Lean.toExpr (ts,p)
