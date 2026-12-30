import ReplayBasis
import Test262SmBreak

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smBreak%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmBreak.lex body | throwError "unsupported SmBreak token"
  let some p := SmBreak.parse ts | throwError "invalid SmBreak test syntax"
  return Lean.toExpr (ts,p)
