import ReplayBasis
import JModelThisClient
import Test262ThisForward

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "thisForward%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ThisForward.lex body | throwError "unsupported ThisForward token"
  let some p := ThisForward.parse ts | throwError "invalid ThisForward test syntax"
  return Lean.toExpr (ts,p)
