import ReplayBasis
import Test262SmTypedForeign

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedForeign%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedForeign.lex body | throwError "unsupported SmTypedForeign token"
  let some p := SmTypedForeign.parse ts | throwError "invalid SmTypedForeign test syntax"
  return Lean.toExpr (ts,p)
