import ReplayBasis
import Test262HarnessRestore

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "harnessRestore%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := HarnessRestore.lex body | throwError "unsupported HarnessRestore token"
  let some p := HarnessRestore.parse ts | throwError "invalid HarnessRestore test syntax"
  return Lean.toExpr (ts,p)
