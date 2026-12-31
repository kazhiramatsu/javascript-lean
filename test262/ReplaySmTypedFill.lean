import ReplayBasis
import Test262SmTypedFill

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedFill%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedFill.lex body | throwError "unsupported SmTypedFill token"
  let some p := SmTypedFill.parse ts | throwError "invalid SmTypedFill test syntax"
  return Lean.toExpr (ts,p)
