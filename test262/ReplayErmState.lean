import ReplayBasis
import Test262ErmState

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "ermState%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErmState.lex body | throwError "unsupported ErmState token"
  let some p := ErmState.parse ts | throwError "invalid ErmState test syntax"
  return Lean.toExpr (ts,p)
