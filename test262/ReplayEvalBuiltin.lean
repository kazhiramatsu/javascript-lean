import ReplayBasis
import Test262EvalBuiltin
import FlowEvalBuiltinFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "evalBuiltin%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalBuiltin.lex body | throwError "unsupported EvalBuiltin token"
  let some p := EvalBuiltin.parse ts | throwError "invalid EvalBuiltin test syntax"
  return Lean.toExpr (ts,p)
