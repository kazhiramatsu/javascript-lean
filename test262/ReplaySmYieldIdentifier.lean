import ReplayBasis
import Test262SmYieldIdentifier

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smYieldIdentifier%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmYieldIdentifier.lex body | throwError "unsupported SmYieldIdentifier token"
  let some p := SmYieldIdentifier.parse ts | throwError "invalid SmYieldIdentifier test syntax"
  return Lean.toExpr (ts,p)
