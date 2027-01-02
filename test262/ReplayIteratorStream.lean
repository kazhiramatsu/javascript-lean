import ReplayBasis
import JModelIteratorStreamScript
import Test262IteratorStream

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "iteratorStreamSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorStream.lexAll body | throwError "unsupported iteratorStream token"
  let some p := IteratorStream.parse ts | throwError "unsupported iteratorStream script"
  return Lean.toExpr (ts,p)

elab "iteratorStreamArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorStream.lexAll body | throwError "unsupported iteratorStreamArray token"
  let some p := IteratorStream.parse ts | throwError "unsupported iteratorStreamArray script"
  return Lean.toExpr (ts,p)
