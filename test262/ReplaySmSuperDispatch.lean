import ReplayBasis
import Test262SmSuperDispatch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperDispatch%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperDispatch.lex body | throwError "unsupported SmSuperDispatch token"
  let some p := SmSuperDispatch.parse ts | throwError "invalid SmSuperDispatch test syntax"
  return Lean.toExpr (ts,p)
