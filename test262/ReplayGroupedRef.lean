import ReplayBasis
import Test262GroupedRef

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "groupedRef%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GroupedRef.lex body | throwError "unsupported GroupedRef token"
  let some p := GroupedRef.parse ts | throwError "invalid GroupedRef test syntax"
  return Lean.toExpr (ts,p)
