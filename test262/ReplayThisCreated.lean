import ReplayBasis
import Test262ThisCreated

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "thisCreated%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ThisCreated.lex body | throwError "unsupported ThisCreated token"
  let some p := ThisCreated.parse ts | throwError "invalid ThisCreated test syntax"
  return Lean.toExpr (ts,p)
