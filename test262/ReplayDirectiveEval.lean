import ReplayBasis
import Test262DirectiveEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "directiveEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DirectiveEval.lex body | throwError "unsupported DirectiveEval token"
  let some p := DirectiveEval.parse ts | throwError "invalid DirectiveEval test syntax"
  return Lean.toExpr (ts,p)
