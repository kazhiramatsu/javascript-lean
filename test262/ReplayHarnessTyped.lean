import ReplayBasis
import Test262HarnessTyped

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "harnessTyped%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := HarnessTyped.lex body | throwError "unsupported HarnessTyped token"
  let some p := HarnessTyped.parse ts | throwError "invalid HarnessTyped test syntax"
  return Lean.toExpr (ts,p)
