import ReplayBasis
import Test262ArrayHigh

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayHighSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayHigh.lexAll body | throwError "unsupported arrayHigh token"
  let some p := ArrayHigh.parse ts | throwError "unsupported arrayHigh script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
