import ReplayBasis
import Test262StackTable

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "stackTable%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StackTable.lex body | throwError "unsupported StackTable token"
  let some p := StackTable.parse ts | throwError "invalid StackTable test syntax"
  return Lean.toExpr (ts,p)
