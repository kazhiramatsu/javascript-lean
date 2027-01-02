import ReplayBasis
import JModelArrayBoundaryFile
import Test262ArrayBoundaryProgram

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayBoundarySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayBoundary.lexAll body | throwError "unsupported arrayBoundary token"
  let some p := ArrayBoundary.parse ts | throwError "unsupported arrayBoundary script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
