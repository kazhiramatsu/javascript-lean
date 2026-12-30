import ReplayBasis
import Test262GlobalSelected

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "globalSelected%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GlobalSelected.lex body | throwError "unsupported GlobalSelected token"
  let some p := GlobalSelected.parse ts | throwError "invalid GlobalSelected test syntax"
  return Lean.toExpr (ts,p)
