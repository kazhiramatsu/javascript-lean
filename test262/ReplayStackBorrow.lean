import ReplayBasis
import Test262StackBorrow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "stackBorrow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StackBorrow.lex body | throwError "unsupported StackBorrow token"
  let some p := StackBorrow.parse ts | throwError "invalid StackBorrow test syntax"
  return Lean.toExpr (ts,p)
