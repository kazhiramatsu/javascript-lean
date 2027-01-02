import ReplayBasis
import Test262EvalSpacing
import FlowEvalSpacingFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "evalSpacing%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalSpacing.lex body | throwError "unsupported EvalSpacing token"
  let some p := EvalSpacing.parse ts | throwError "invalid EvalSpacing test syntax"
  return Lean.toExpr (ts,p)
