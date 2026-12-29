import ReplayBasis
import Test262NumericGuards

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "numericGuards%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumericGuards.lex body | throwError "unsupported NumericGuards token"
  let some p := NumericGuards.parse ts | throwError "invalid NumericGuards test syntax"
  return Lean.toExpr (ts,p)
