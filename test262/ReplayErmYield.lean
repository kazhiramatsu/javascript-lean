import ReplayBasis
import Test262ErmYield

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "ermYield%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErmYield.lex body | throwError "unsupported ErmYield token"
  let some p := ErmYield.parse ts | throwError "invalid ErmYield test syntax"
  return Lean.toExpr (ts,p)
