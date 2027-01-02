import ReplayBasis
import JModelComputedCoerceFile
import Test262ComputedCoerce

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "computedCoerce%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ComputedCoerce.lex body | throwError "unsupported ComputedCoerce token"
  let some p := ComputedCoerce.parse ts | throwError "invalid ComputedCoerce test syntax"
  return Lean.toExpr (ts,p)
