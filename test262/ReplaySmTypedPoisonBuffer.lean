import ReplayBasis
import Test262SmTypedPoisonBuffer

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedPoisonBuffer%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedPoisonBuffer.lex body | throwError "unsupported SmTypedPoisonBuffer token"
  let some p := SmTypedPoisonBuffer.parse ts | throwError "invalid SmTypedPoisonBuffer test syntax"
  return Lean.toExpr (ts,p)
