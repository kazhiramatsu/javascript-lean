import ReplayBasis
import Test262GlobalVisibility
import FlowGlobalVisibilityFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "globalVisibility%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GlobalVisibility.lex body | throwError "unsupported GlobalVisibility token"
  let some p := GlobalVisibility.parse ts | throwError "invalid GlobalVisibility test syntax"
  return Lean.toExpr (ts,p)
