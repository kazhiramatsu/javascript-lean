import ReplayBasis
import Test262SmTypedBuffer

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedBuffer%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedBuffer.lex body | throwError "unsupported SmTypedBuffer token"
  let some p := SmTypedBuffer.parse ts | throwError "invalid SmTypedBuffer test syntax"
  return Lean.toExpr (ts,p)
