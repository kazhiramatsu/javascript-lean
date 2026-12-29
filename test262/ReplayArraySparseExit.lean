import ReplayBasis
import Test262ArraySparseExit

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arraySparseExitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySparseExit.lexAll body | throwError "unsupported arraySparseExit token"
  let some p := ArraySparseExit.parse ts | throwError "unsupported arraySparseExit script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
