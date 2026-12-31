import ReplayBasis
import Test262SmTypedWrap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedWrap%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedWrap.lex body | throwError "unsupported SmTypedWrap token"
  let some p := SmTypedWrap.parse ts | throwError "invalid SmTypedWrap test syntax"
  return Lean.toExpr (ts,p)
