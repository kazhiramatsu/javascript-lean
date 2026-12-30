import ReplayBasis
import Test262SmStrictPut

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smStrictPut%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictPut.lex body | throwError "unsupported SmStrictPut token"
  let some p := SmStrictPut.parse ts | throwError "invalid SmStrictPut test syntax"
  return Lean.toExpr (ts,p)
