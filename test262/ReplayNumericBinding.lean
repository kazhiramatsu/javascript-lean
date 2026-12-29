import ReplayBasis
import Test262NumericBinding

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "numericBinding%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumericBinding.lex body | throwError "unsupported NumericBinding token"
  let some p := NumericBinding.parse ts | throwError "invalid NumericBinding test syntax"
  return Lean.toExpr (ts,p)
