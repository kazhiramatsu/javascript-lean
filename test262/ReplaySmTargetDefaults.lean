import ReplayBasis
import Test262SmTargetDefaults

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTargetDefaults%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTargetDefaults.lex body | throwError "unsupported SmTargetDefaults token"
  let some p := SmTargetDefaults.parse ts | throwError "invalid SmTargetDefaults test syntax"
  return Lean.toExpr (ts,p)
