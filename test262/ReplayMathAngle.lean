import ReplayBasis
import Test262MathAngle

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "mathAngle%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MathAngle.lex body | throwError "unsupported MathAngle token"
  let some p := MathAngle.parse ts | throwError "invalid MathAngle test syntax"
  return Lean.toExpr (ts,p)
