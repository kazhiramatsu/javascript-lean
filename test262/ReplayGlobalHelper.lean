import ReplayBasis
import Test262GlobalHelper

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "globalHelper%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GlobalHelper.lex body | throwError "unsupported GlobalHelper token"
  let some p := GlobalHelper.parse ts | throwError "invalid GlobalHelper test syntax"
  return Lean.toExpr (ts,p)
