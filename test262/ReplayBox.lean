import ReplayBasis
import Test262ObjectBox
import FlowClassBoxFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "objectBoxSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectBox.lexAll body | throwError "unsupported Object conversion token"
  let some p := ObjectBox.parse ts | throwError "unsupported Object conversion script"
  return Lean.toExpr (ts,p)
