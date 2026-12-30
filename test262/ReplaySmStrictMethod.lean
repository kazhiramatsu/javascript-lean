import ReplayBasis
import Test262SmStrictMethod

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smStrictMethod%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictMethod.lex body | throwError "unsupported SmStrictMethod token"
  let some p := SmStrictMethod.parse ts | throwError "invalid SmStrictMethod test syntax"
  return Lean.toExpr (ts,p)
