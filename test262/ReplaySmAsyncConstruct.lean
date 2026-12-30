import ReplayBasis
import Test262SmAsyncConstruct

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smAsyncConstruct%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmAsyncConstruct.lex body | throwError "unsupported SmAsyncConstruct token"
  let some p := SmAsyncConstruct.parse ts | throwError "invalid SmAsyncConstruct test syntax"
  return Lean.toExpr (ts,p)
