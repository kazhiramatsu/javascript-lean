import ReplayBasis
import Test262SmSuperOnce

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperOnce%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperOnce.lex body | throwError "unsupported SmSuperOnce token"
  let some p := SmSuperOnce.parse ts | throwError "invalid SmSuperOnce test syntax"
  return Lean.toExpr (ts,p)
