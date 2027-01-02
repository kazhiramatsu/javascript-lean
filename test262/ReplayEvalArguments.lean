import ReplayBasis
import Test262EvalArguments
import FlowEvalArgumentsFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "evalArguments%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalArguments.lex body | throwError "unsupported EvalArguments token"
  let some p := EvalArguments.parse ts | throwError "invalid EvalArguments test syntax"
  return Lean.toExpr (ts,p)
