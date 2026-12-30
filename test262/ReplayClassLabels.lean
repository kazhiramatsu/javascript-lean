import ReplayBasis
import Test262ClassLabels

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "classLabels%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassLabels.lex body | throwError "unsupported ClassLabels token"
  let some p := ClassLabels.parse ts | throwError "invalid ClassLabels test syntax"
  return Lean.toExpr (ts,p)
