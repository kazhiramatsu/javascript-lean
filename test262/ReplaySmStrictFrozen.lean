import ReplayBasis
import Test262SmStrictFrozen

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smStrictFrozen%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictFrozen.lex body | throwError "unsupported SmStrictFrozen token"
  let some p := SmStrictFrozen.parse ts | throwError "invalid SmStrictFrozen test syntax"
  return Lean.toExpr (ts,p)
