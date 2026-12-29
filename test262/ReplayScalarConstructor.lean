import ReplayBasis
import Test262ScalarConstructor

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "scalarConstructor%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ScalarConstructor.lex body | throwError "unsupported ScalarConstructor token"
  let some p := ScalarConstructor.parse ts | throwError "invalid ScalarConstructor test syntax"
  return Lean.toExpr (ts,p)
