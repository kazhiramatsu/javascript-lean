import ReplayBasis
import JModelRelationFile
import Test262RelationOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "relationOrder%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RelationOrder.lex body | throwError "unsupported RelationOrder token"
  let some p := RelationOrder.parse ts | throwError "invalid RelationOrder test syntax"
  return Lean.toExpr (ts,p)
