import ReplayBasis
import Test262NumericUnits

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "numericUnits%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumericUnits.lex body | throwError "unsupported NumericUnits token"
  let some p := NumericUnits.parse ts | throwError "invalid NumericUnits test syntax"
  return Lean.toExpr (ts,p)
