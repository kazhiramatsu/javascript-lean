import ReplayBasis
import Test262ComputedAccess
import FlowClassAccessFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "computedAccess%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ComputedAccess.lex body | throwError "unsupported ComputedAccess token"
  let some p := ComputedAccess.parse ts | throwError "invalid ComputedAccess test syntax"
  return Lean.toExpr (ts,p)
