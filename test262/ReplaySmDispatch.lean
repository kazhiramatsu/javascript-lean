import ReplayBasis
import Test262SmDispatch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smDispatch%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmDispatch.lex body | throwError "unsupported SmDispatch token"
  let some p := SmDispatch.parse ts | throwError "invalid SmDispatch test syntax"
  return Lean.toExpr (ts,p)
