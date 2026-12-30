import ReplayBasis
import Test262SmSuperUpdate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperUpdate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperUpdate.lex body | throwError "unsupported SmSuperUpdate token"
  let some p := SmSuperUpdate.parse ts | throwError "invalid SmSuperUpdate test syntax"
  return Lean.toExpr (ts,p)
