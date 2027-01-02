import ReplayBasis
import JModelComputedNumericFile
import Test262ComputedNumeric

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "computedNumeric%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ComputedNumeric.lex body | throwError "unsupported ComputedNumeric token"
  let some p := ComputedNumeric.parse ts | throwError "invalid ComputedNumeric test syntax"
  return Lean.toExpr (ts,p)
