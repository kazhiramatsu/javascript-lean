import ReplayBasis
import Test262ClassPoison

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "classPoison%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassPoison.lex body | throwError "unsupported ClassPoison token"
  let some p := ClassPoison.parse ts | throwError "invalid ClassPoison test syntax"
  return Lean.toExpr (ts,p)
