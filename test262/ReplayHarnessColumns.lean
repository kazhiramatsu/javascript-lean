import ReplayBasis
import ByteConversionValues
import Test262HarnessColumns

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "harnessColumns%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := HarnessColumns.lex body | throwError "unsupported HarnessColumns token"
  let some p := HarnessColumns.parse ts | throwError "invalid HarnessColumns test syntax"
  return Lean.toExpr (ts,p)
