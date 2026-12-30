import ReplayBasis
import Test262RelationalEffects

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "relationalEffects%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RelationalEffects.lex body | throwError "unsupported RelationalEffects token"
  let some p := RelationalEffects.parse ts | throwError "invalid RelationalEffects test syntax"
  return Lean.toExpr (ts,p)
