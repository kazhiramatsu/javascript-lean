import ReplayBasis
import Test262EvalSyntax
import Test262EvalResult

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "evalResult%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalResult.lex body | throwError "unsupported EvalResult token"
  let some p := EvalResult.parse ts | throwError "invalid EvalResult test syntax"
  return Lean.toExpr (ts,p)

elab "evalSyntax%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalSyntax.lex body | throwError "unsupported EvalSyntax token"
  let some p := EvalSyntax.parse ts | throwError "invalid EvalSyntax test syntax"
  return Lean.toExpr (ts,p)
