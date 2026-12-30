import ReplayBasis
import Test262SmClassCallback

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smClassCallback%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmClassCallback.lex body | throwError "unsupported SmClassCallback token"
  let some p := SmClassCallback.parse ts | throwError "invalid SmClassCallback test syntax"
  return Lean.toExpr (ts,p)
