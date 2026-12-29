import ReplayBasis
import Test262MathSumIterator

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "mathSumIterator%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MathSumIterator.lex body | throwError "unsupported MathSumIterator token"
  let some p := MathSumIterator.parse ts | throwError "invalid MathSumIterator test syntax"
  return Lean.toExpr (ts,p)
