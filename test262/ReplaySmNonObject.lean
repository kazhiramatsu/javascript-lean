import ReplayBasis
import Test262SmNonObject

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smNonObject%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmNonObject.lex body | throwError "unsupported SmNonObject token"
  let some p := SmNonObject.parse ts | throwError "invalid SmNonObject test syntax"
  return Lean.toExpr (ts,p)
