import ReplayBasis
import Test262ArrowTemplate

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 42000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrowTemplate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrowTemplate.lex body | throwError "unsupported ArrowTemplate token"
  let some p := ArrowTemplate.parse ts | throwError "invalid ArrowTemplate test syntax"
  return Lean.toExpr (ts,p)
