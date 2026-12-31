import ReplayBasis
import Test262SmTypedSeal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedSeal%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedSeal.lex body | throwError "unsupported SmTypedSeal token"
  let some p := SmTypedSeal.parse ts | throwError "invalid SmTypedSeal test syntax"
  return Lean.toExpr (ts,p)
