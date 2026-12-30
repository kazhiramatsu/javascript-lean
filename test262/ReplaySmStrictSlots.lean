import ReplayBasis
import Test262SmStrictSlots

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smStrictSlots%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictSlots.lex body | throwError "unsupported SmStrictSlots token"
  let some p := SmStrictSlots.parse ts | throwError "invalid SmStrictSlots test syntax"
  return Lean.toExpr (ts,p)
