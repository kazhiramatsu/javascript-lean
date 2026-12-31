import ReplayBasis
import Test262SmTypedFixed

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedFixed%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedFixed.lex body | throwError "unsupported SmTypedFixed token"
  let some p := SmTypedFixed.parse ts | throwError "invalid SmTypedFixed test syntax"
  return Lean.toExpr (ts,p)
