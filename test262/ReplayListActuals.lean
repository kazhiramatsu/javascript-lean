import ReplayBasis
import Test262ListActuals

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "listActuals%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ListActuals.lex body | throwError "unsupported ListActuals token"
  let some p := ListActuals.parse ts | throwError "invalid ListActuals test syntax"
  return Lean.toExpr (ts,p)
