import ReplayBasis
import Test262SmStrictArray

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smStrictArray%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictArray.lex body | throwError "unsupported SmStrictArray token"
  let some p := SmStrictArray.parse ts | throwError "invalid SmStrictArray test syntax"
  return Lean.toExpr (ts,p)
