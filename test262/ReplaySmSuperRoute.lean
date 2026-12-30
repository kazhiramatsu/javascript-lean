import ReplayBasis
import Test262SmSuperRoute

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperRoute%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperRoute.lex body | throwError "unsupported SmSuperRoute token"
  let some p := SmSuperRoute.parse ts | throwError "invalid SmSuperRoute test syntax"
  return Lean.toExpr (ts,p)
