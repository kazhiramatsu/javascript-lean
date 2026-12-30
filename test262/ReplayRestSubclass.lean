import ReplayBasis
import Test262RestSubclass

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "restSubclass%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RestSubclass.lex body | throwError "unsupported RestSubclass token"
  let some p := RestSubclass.parse ts | throwError "invalid RestSubclass test syntax"
  return Lean.toExpr (ts,p)
