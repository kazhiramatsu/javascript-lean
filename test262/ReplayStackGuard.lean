import ReplayBasis
import Test262StackGuard

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "stackGuard%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StackGuard.lex body | throwError "unsupported StackGuard token"
  let some p := StackGuard.parse ts | throwError "invalid StackGuard test syntax"
  return Lean.toExpr (ts,p)
