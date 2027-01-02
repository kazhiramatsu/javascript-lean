import ReplayBasis
import Test262GlobalTop
import FlowGlobalTopFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "globalTop%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GlobalTop.lex body | throwError "unsupported GlobalTop token"
  let some p := GlobalTop.parse ts | throwError "invalid GlobalTop test syntax"
  return Lean.toExpr (ts,p)
