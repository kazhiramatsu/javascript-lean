import ReplayBasis
import Test262SmClassArrow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smClassArrow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmClassArrow.lex body | throwError "unsupported SmClassArrow token"
  let some p := SmClassArrow.parse ts | throwError "invalid SmClassArrow test syntax"
  return Lean.toExpr (ts,p)
