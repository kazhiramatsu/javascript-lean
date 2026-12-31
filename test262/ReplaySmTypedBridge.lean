import ReplayBasis
import Test262SmTypedBridge

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedBridge%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedBridge.lex body | throwError "unsupported SmTypedBridge token"
  let some p := SmTypedBridge.parse ts | throwError "invalid SmTypedBridge test syntax"
  return Lean.toExpr (ts,p)
