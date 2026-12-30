import ReplayBasis
import Test262LineEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "lineEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LineEval.lex body | throwError "unsupported LineEval token"
  let some p := LineEval.parse ts | throwError "invalid LineEval test syntax"
  return Lean.toExpr (ts,p)
