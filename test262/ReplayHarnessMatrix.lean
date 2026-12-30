import ReplayBasis
import Test262HarnessMatrix

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "harnessMatrix%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := HarnessMatrix.lex body | throwError "unsupported HarnessMatrix token"
  let some p := HarnessMatrix.parse ts | throwError "invalid HarnessMatrix test syntax"
  return Lean.toExpr (ts,p)
