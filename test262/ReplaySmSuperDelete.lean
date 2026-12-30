import ReplayBasis
import Test262SmSuperDelete

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperDelete%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperDelete.lex body | throwError "unsupported SmSuperDelete token"
  let some p := SmSuperDelete.parse ts | throwError "invalid SmSuperDelete test syntax"
  return Lean.toExpr (ts,p)
