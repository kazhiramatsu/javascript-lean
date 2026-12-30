import ReplayBasis
import Test262AsyncSelfWait

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncSelfWait%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncSelfWait.lex body | throwError "unsupported AsyncSelfWait token"
  let some p := AsyncSelfWait.parse ts | throwError "invalid AsyncSelfWait test syntax"
  return Lean.toExpr (ts,p)
