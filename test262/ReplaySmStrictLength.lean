import ReplayBasis
import Test262SmStrictLength

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smStrictLength%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictLength.lex body | throwError "unsupported SmStrictLength token"
  let some p := SmStrictLength.parse ts | throwError "invalid SmStrictLength test syntax"
  return Lean.toExpr (ts,p)
