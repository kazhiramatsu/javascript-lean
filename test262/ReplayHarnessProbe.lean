import ReplayBasis
import Test262HarnessProbe

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "harnessProbe%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := HarnessProbe.lex body | throwError "unsupported HarnessProbe token"
  let some p := HarnessProbe.parse ts | throwError "invalid HarnessProbe test syntax"
  return Lean.toExpr (ts,p)
