import ReplayBasis
import Test262StringLineEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "stringLineEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringLineEval.lex body | throwError "unsupported StringLineEval token"
  let some p := StringLineEval.parse ts | throwError "invalid StringLineEval test syntax"
  return Lean.toExpr (ts,p)
