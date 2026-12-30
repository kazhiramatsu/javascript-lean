import ReplayBasis
import Test262ErmFlow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "ermFlow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErmFlow.lex body | throwError "unsupported ErmFlow token"
  let some p := ErmFlow.parse ts | throwError "invalid ErmFlow test syntax"
  return Lean.toExpr (ts,p)
