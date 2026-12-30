import ReplayBasis
import Test262AsyncSelfDone

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncSelfDone%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncSelfDone.lex body | throwError "unsupported AsyncSelfDone token"
  let some p := AsyncSelfDone.parse ts | throwError "invalid AsyncSelfDone test syntax"
  return Lean.toExpr (ts,p)
