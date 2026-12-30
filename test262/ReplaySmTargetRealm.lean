import ReplayBasis
import Test262SmTargetRealm

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTargetRealm%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTargetRealm.lex body | throwError "unsupported SmTargetRealm token"
  let some p := SmTargetRealm.parse ts | throwError "invalid SmTargetRealm test syntax"
  return Lean.toExpr (ts,p)
