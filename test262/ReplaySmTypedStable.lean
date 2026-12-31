import ReplayBasis
import Test262SmTypedStable

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedStable%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedStable.lex body | throwError "unsupported SmTypedStable token"
  let some p := SmTypedStable.parse ts | throwError "invalid SmTypedStable test syntax"
  return Lean.toExpr (ts,p)
