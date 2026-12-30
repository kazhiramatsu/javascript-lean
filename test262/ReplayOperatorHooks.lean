import ReplayBasis
import Test262OperatorHooks

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "operatorHooks%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := OperatorHooks.lex body | throwError "unsupported OperatorHooks token"
  let some p := OperatorHooks.parse ts | throwError "invalid OperatorHooks test syntax"
  return Lean.toExpr (ts,p)
