import ReplayBasis
import Test262MathRandom

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "mathRandom%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MathRandom.lex body | throwError "unsupported MathRandom token"
  let some p := MathRandom.parse ts | throwError "invalid MathRandom test syntax"
  return Lean.toExpr (ts,p)
