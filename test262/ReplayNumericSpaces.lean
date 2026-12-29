import ReplayBasis
import Test262NumericSpaces

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "numericSpaces%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumericSpaces.lex body | throwError "unsupported NumericSpaces token"
  let some p := NumericSpaces.parse ts | throwError "invalid NumericSpaces test syntax"
  return Lean.toExpr (ts,p)
