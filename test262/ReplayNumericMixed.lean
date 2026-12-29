import ReplayBasis
import Test262NumericMixed

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "numericMixed%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumericMixed.lex body | throwError "unsupported NumericMixed token"
  let some p := NumericMixed.parse ts | throwError "invalid NumericMixed test syntax"
  return Lean.toExpr (ts,p)
