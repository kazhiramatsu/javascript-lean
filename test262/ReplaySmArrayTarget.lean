import ReplayBasis
import Test262SmArrayTarget

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smArrayTarget%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmArrayTarget.lex body | throwError "unsupported SmArrayTarget token"
  let some p := SmArrayTarget.parse ts | throwError "invalid SmArrayTarget test syntax"
  return Lean.toExpr (ts,p)
