import ReplayBasis
import Test262SmSuperEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperEval.lex body | throwError "unsupported SmSuperEval token"
  let some p := SmSuperEval.parse ts | throwError "invalid SmSuperEval test syntax"
  return Lean.toExpr (ts,p)
