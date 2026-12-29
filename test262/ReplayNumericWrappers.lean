import ReplayBasis
import Test262NumericWrappers

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "numericWrappers%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumericWrappers.lex body | throwError "unsupported NumericWrappers token"
  let some p := NumericWrappers.parse ts | throwError "invalid NumericWrappers test syntax"
  return Lean.toExpr (ts,p)
