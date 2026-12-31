import ReplayBasis
import Test262SmTypedTies

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedTies%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedTies.lex body | throwError "unsupported SmTypedTies token"
  let some p := SmTypedTies.parse ts | throwError "invalid SmTypedTies test syntax"
  return Lean.toExpr (ts,p)
