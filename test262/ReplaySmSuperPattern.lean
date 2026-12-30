import ReplayBasis
import Test262SmSuperPattern

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperPattern%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperPattern.lex body | throwError "unsupported SmSuperPattern token"
  let some p := SmSuperPattern.parse ts | throwError "invalid SmSuperPattern test syntax"
  return Lean.toExpr (ts,p)
