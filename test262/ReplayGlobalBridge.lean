import ReplayBasis
import Test262GlobalBridge

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "globalBridge%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GlobalBridge.lex body | throwError "unsupported GlobalBridge token"
  let some p := GlobalBridge.parse ts | throwError "invalid GlobalBridge test syntax"
  return Lean.toExpr (ts,p)
