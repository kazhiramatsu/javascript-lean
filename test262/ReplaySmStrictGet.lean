import ReplayBasis
import Test262SmStrictGet

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smStrictGet%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictGet.lex body | throwError "unsupported SmStrictGet token"
  let some p := SmStrictGet.parse ts | throwError "invalid SmStrictGet test syntax"
  return Lean.toExpr (ts,p)
