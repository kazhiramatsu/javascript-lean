import ReplayBasis
import Test262RelationMethod

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "relationMethod%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RelationMethod.lex body | throwError "unsupported RelationMethod token"
  let some p := RelationMethod.parse ts | throwError "invalid RelationMethod test syntax"
  return Lean.toExpr (ts,p)
