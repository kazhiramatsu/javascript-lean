import ReplayBasis
import Test262RelationCode

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "relationCode%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RelationCode.lex body | throwError "unsupported RelationCode token"
  let some p := RelationCode.parse ts | throwError "invalid RelationCode test syntax"
  return Lean.toExpr (ts,p)
