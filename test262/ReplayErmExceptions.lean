import ReplayBasis
import Test262ErmExceptions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "ermExceptions%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErmExceptions.lex body | throwError "unsupported ErmExceptions token"
  let some p := ErmExceptions.parse ts | throwError "invalid ErmExceptions test syntax"
  return Lean.toExpr (ts,p)
