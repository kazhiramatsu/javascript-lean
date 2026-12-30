import ReplayBasis
import Test262AsyncSelf

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncSelf%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncSelf.lex body | throwError "unsupported AsyncSelf token"
  let some p := AsyncSelf.parse ts | throwError "invalid AsyncSelf test syntax"
  return Lean.toExpr (ts,p)
