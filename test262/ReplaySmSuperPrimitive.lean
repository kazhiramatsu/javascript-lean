import ReplayBasis
import Test262SmSuperPrimitive

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperPrimitive%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperPrimitive.lex body | throwError "unsupported SmSuperPrimitive token"
  let some p := SmSuperPrimitive.parse ts | throwError "invalid SmSuperPrimitive test syntax"
  return Lean.toExpr (ts,p)
