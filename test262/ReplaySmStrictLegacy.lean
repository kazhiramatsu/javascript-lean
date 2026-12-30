import ReplayBasis
import Test262SmStrictLegacy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smStrictLegacy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictLegacy.lex body | throwError "unsupported SmStrictLegacy token"
  let some p := SmStrictLegacy.parse ts | throwError "invalid SmStrictLegacy test syntax"
  return Lean.toExpr (ts,p)
