import ReplayBasis
import Test262ErmLocal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "ermLocal%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErmLocal.lex body | throwError "unsupported ErmLocal token"
  let some p := ErmLocal.parse ts | throwError "invalid ErmLocal test syntax"
  return Lean.toExpr (ts,p)
