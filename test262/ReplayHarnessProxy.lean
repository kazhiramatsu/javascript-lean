import ReplayBasis
import Test262HarnessProxy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "harnessProxy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := HarnessProxy.lex body | throwError "unsupported HarnessProxy token"
  let some p := HarnessProxy.parse ts | throwError "invalid HarnessProxy test syntax"
  return Lean.toExpr (ts,p)
