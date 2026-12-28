import ReplayBasis
import Test262PrivateExponent

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "privateExponent%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PrivateExponent.lex body | throwError "unsupported PrivateExponent token"
  let some p := PrivateExponent.parse ts | throwError "invalid PrivateExponent test syntax"
  return Lean.toExpr (ts,p)
