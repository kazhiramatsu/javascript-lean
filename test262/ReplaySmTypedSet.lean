import ReplayBasis
import Test262SmTypedSet

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedSet%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedSet.lex body | throwError "unsupported SmTypedSet token"
  let some p := SmTypedSet.parse ts | throwError "invalid SmTypedSet test syntax"
  return Lean.toExpr (ts,p)
