import ReplayBasis
import Test262AwaitName

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "awaitName%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AwaitName.lex body | throwError "unsupported AwaitName token"
  let some p := AwaitName.parse ts | throwError "invalid AwaitName test syntax"
  return Lean.toExpr (ts,p)
