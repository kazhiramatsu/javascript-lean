import ReplayBasis
import Test262SmTypedEmpty

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedEmpty%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedEmpty.lex body | throwError "unsupported SmTypedEmpty token"
  let some p := SmTypedEmpty.parse ts | throwError "invalid SmTypedEmpty test syntax"
  return Lean.toExpr (ts,p)
