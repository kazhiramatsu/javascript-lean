import ReplayBasis
import Test262MathGather

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "mathGather%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MathGather.lex body | throwError "unsupported MathGather token"
  let some p := MathGather.parse ts | throwError "invalid MathGather test syntax"
  return Lean.toExpr (ts,p)
