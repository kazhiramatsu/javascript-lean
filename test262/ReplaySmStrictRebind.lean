import ReplayBasis
import Test262SmStrictRebind

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smStrictRebind%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictRebind.lex body | throwError "unsupported SmStrictRebind token"
  let some p := SmStrictRebind.parse ts | throwError "invalid SmStrictRebind test syntax"
  return Lean.toExpr (ts,p)
