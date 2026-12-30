import ReplayBasis
import Test262SmClassEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smClassEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmClassEval.lex body | throwError "unsupported SmClassEval token"
  let some p := SmClassEval.parse ts | throwError "invalid SmClassEval test syntax"
  return Lean.toExpr (ts,p)
