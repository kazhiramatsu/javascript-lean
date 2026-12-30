import ReplayBasis
import Test262SmAwaitArrow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smAwaitArrow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmAwaitArrow.lex body | throwError "unsupported SmAwaitArrow token"
  let some p := SmAwaitArrow.parse ts | throwError "invalid SmAwaitArrow test syntax"
  return Lean.toExpr (ts,p)
