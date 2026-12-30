import ReplayBasis
import Test262AsyncLines

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncLines%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncLines.lex body | throwError "unsupported AsyncLines token"
  let some p := AsyncLines.parse ts | throwError "invalid AsyncLines test syntax"
  return Lean.toExpr (ts,p)
