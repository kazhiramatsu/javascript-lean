import ReplayBasis
import Test262EqualityEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "equalityEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EqualityEval.lex body | throwError "unsupported EqualityEval token"
  let some p := EqualityEval.parse ts | throwError "invalid EqualityEval test syntax"
  return Lean.toExpr (ts,p)
