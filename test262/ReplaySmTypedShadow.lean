import ReplayBasis
import Test262SmTypedShadow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedShadow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedShadow.lex body | throwError "unsupported SmTypedShadow token"
  let some p := SmTypedShadow.parse ts | throwError "invalid SmTypedShadow test syntax"
  return Lean.toExpr (ts,p)
