import ReplayBasis
import Test262EqualityThrow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "equalityThrow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EqualityThrow.lex body | throwError "unsupported EqualityThrow token"
  let some p := EqualityThrow.parse ts | throwError "invalid EqualityThrow test syntax"
  return Lean.toExpr (ts,p)
