import ReplayBasis
import Test262SmSuperIteration

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperIteration%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperIteration.lex body | throwError "unsupported SmSuperIteration token"
  let some p := SmSuperIteration.parse ts | throwError "invalid SmSuperIteration test syntax"
  return Lean.toExpr (ts,p)
