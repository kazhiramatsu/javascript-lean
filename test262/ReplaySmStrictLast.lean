import ReplayBasis
import Test262SmStrictLast

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smStrictLast%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictLast.lex body | throwError "unsupported SmStrictLast token"
  let some p := SmStrictLast.parse ts | throwError "invalid SmStrictLast test syntax"
  return Lean.toExpr (ts,p)
