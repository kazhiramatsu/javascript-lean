import ReplayBasis
import Test262SmAsyncProperty

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smAsyncProperty%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmAsyncProperty.lex body | throwError "unsupported SmAsyncProperty token"
  let some p := SmAsyncProperty.parse ts | throwError "invalid SmAsyncProperty test syntax"
  return Lean.toExpr (ts,p)
