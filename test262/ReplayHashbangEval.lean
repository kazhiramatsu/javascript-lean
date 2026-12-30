import ReplayBasis
import Test262HashbangEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "hashbangEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := HashbangEval.lex body | throwError "unsupported HashbangEval token"
  let some p := HashbangEval.parse ts | throwError "invalid HashbangEval test syntax"
  return Lean.toExpr (ts,p)
