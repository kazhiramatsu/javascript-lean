import ReplayBasis
import JModelArraySpliceWrites
import Test262ArraySpliceWrites

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arraySpliceWritesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySpliceWrites.lexAll body | throwError "unsupported arraySpliceWrites token"
  let some p := ArraySpliceWrites.parse ts | throwError "unsupported arraySpliceWrites script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
