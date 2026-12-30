import ReplayBasis
import Test262SmArraySubclass

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smArraySubclass%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmArraySubclass.lex body | throwError "unsupported SmArraySubclass token"
  let some p := SmArraySubclass.parse ts | throwError "invalid SmArraySubclass test syntax"
  return Lean.toExpr (ts,p)
