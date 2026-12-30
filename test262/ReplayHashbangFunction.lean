import ReplayBasis
import Test262HashbangFunction

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "hashbangFunction%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := HashbangFunction.lex body | throwError "unsupported HashbangFunction token"
  let some p := HashbangFunction.parse ts | throwError "invalid HashbangFunction test syntax"
  return Lean.toExpr (ts,p)
