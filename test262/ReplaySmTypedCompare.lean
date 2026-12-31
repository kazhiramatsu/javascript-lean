import ReplayBasis
import Test262SmTypedCompare

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedCompare%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedCompare.lex body | throwError "unsupported SmTypedCompare token"
  let some p := SmTypedCompare.parse ts | throwError "invalid SmTypedCompare test syntax"
  return Lean.toExpr (ts,p)
