import ReplayBasis
import Test262SmTypedOffset

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedOffset%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedOffset.lex body | throwError "unsupported SmTypedOffset token"
  let some p := SmTypedOffset.parse ts | throwError "invalid SmTypedOffset test syntax"
  return Lean.toExpr (ts,p)
