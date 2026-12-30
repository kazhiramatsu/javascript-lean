import ReplayBasis
import Test262AsyncSelfThrow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncSelfThrow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncSelfThrow.lex body | throwError "unsupported AsyncSelfThrow token"
  let some p := AsyncSelfThrow.parse ts | throwError "invalid AsyncSelfThrow test syntax"
  return Lean.toExpr (ts,p)
