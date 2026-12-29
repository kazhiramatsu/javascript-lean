import ReplayBasis
import Test262ScalarArgument

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "scalarArgument%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ScalarArgument.lex body | throwError "unsupported ScalarArgument token"
  let some p := ScalarArgument.parse ts | throwError "invalid ScalarArgument test syntax"
  return Lean.toExpr (ts,p)
