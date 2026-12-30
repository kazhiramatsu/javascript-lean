import ReplayBasis
import Test262ErmSync

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "ermSync%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErmSync.lex body | throwError "unsupported ErmSync token"
  let some p := ErmSync.parse ts | throwError "invalid ErmSync test syntax"
  return Lean.toExpr (ts,p)
