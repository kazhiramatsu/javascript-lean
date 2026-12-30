import ReplayBasis
import Test262SmSuperSpread

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperSpread%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperSpread.lex body | throwError "unsupported SmSuperSpread token"
  let some p := SmSuperSpread.parse ts | throwError "invalid SmSuperSpread test syntax"
  return Lean.toExpr (ts,p)
