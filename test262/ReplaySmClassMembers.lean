import ReplayBasis
import Test262SmClassMembers

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smClassMembers%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmClassMembers.lex body | throwError "unsupported SmClassMembers token"
  let some p := SmClassMembers.parse ts | throwError "invalid SmClassMembers test syntax"
  return Lean.toExpr (ts,p)
