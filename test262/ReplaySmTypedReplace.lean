import ReplayBasis
import Test262SmTypedReplace

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedReplace%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedReplace.lex body | throwError "unsupported SmTypedReplace token"
  let some p := SmTypedReplace.parse ts | throwError "invalid SmTypedReplace test syntax"
  return Lean.toExpr (ts,p)
