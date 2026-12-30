import ReplayBasis
import Test262HarnessGlobal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "harnessGlobal%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := HarnessGlobal.lex body | throwError "unsupported HarnessGlobal token"
  let some p := HarnessGlobal.parse ts | throwError "invalid HarnessGlobal test syntax"
  return Lean.toExpr (ts,p)
