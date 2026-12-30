import ReplayBasis
import Test262HarnessDates

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "harnessDates%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := HarnessDates.lex body | throwError "unsupported HarnessDates token"
  let some p := HarnessDates.parse ts | throwError "invalid HarnessDates test syntax"
  return Lean.toExpr (ts,p)
