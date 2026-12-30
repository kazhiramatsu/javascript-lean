import ReplayBasis
import Test262HarnessRoster

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "harnessRoster%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := HarnessRoster.lex body | throwError "unsupported HarnessRoster token"
  let some p := HarnessRoster.parse ts | throwError "invalid HarnessRoster test syntax"
  return Lean.toExpr (ts,p)
