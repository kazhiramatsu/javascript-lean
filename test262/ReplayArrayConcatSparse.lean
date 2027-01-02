import ReplayBasis
import Test262ArrayConcatSparse
import JModelArrayClient
import JModelConcatPhases

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayConcatSparseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayConcatSparse.lexAll body | throwError "unsupported arrayConcatSparse token"
  let some p := ArrayConcatSparse.parse ts | throwError "unsupported arrayConcatSparse script"
  return Lean.toExpr (ts,p)
