import ReplayBasis
import Test262SmStrictShrink

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smStrictShrink%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictShrink.lex body | throwError "unsupported SmStrictShrink token"
  let some p := SmStrictShrink.parse ts | throwError "invalid SmStrictShrink test syntax"
  return Lean.toExpr (ts,p)
