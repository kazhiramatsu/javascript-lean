import ReplayBasis
import ByteConversionValues
import Test262MathHalf

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "mathHalf%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MathHalf.lex body | throwError "unsupported MathHalf token"
  let some p := MathHalf.parse ts | throwError "invalid MathHalf test syntax"
  return Lean.toExpr (ts,p)
