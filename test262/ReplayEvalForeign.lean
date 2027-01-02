import ReplayBasis
import Test262EvalForeign
import FlowEvalForeignFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "evalForeign%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalForeign.lex body | throwError "unsupported EvalForeign token"
  let some p := EvalForeign.parse ts | throwError "invalid EvalForeign test syntax"
  return Lean.toExpr (ts,p)
