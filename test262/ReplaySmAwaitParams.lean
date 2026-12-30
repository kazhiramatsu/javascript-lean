import ReplayBasis
import Test262SmAwaitParams

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smAwaitParams%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmAwaitParams.lex body | throwError "unsupported SmAwaitParams token"
  let some p := SmAwaitParams.parse ts | throwError "invalid SmAwaitParams test syntax"
  return Lean.toExpr (ts,p)
