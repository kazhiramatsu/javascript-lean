import ReplayBasis
import Test262EvalInherited
import FlowEvalInheritedFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "evalInherited%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EvalInherited.lex body | throwError "unsupported EvalInherited token"
  let some p := EvalInherited.parse ts | throwError "invalid EvalInherited test syntax"
  return Lean.toExpr (ts,p)
