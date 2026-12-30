import ReplayBasis
import Test262ClassForwardArgs

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "classForwardArgs%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassForwardArgs.lex body | throwError "unsupported ClassForwardArgs token"
  let some p := ClassForwardArgs.parse ts | throwError "invalid ClassForwardArgs test syntax"
  return Lean.toExpr (ts,p)
