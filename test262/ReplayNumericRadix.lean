import ReplayBasis
import Test262NumericRadix

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "numericRadix%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumericRadix.lex body | throwError "unsupported NumericRadix token"
  let some p := NumericRadix.parse ts | throwError "invalid NumericRadix test syntax"
  return Lean.toExpr (ts,p)
