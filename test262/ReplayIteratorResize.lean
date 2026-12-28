import ReplayBasis
import Test262IteratorRegrow
import Test262IteratorResize

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "iteratorResizeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorResize.lexAll body | throwError "unsupported iteratorResize token"
  let some p := IteratorResize.parse ts | throwError "unsupported iteratorResize script"
  return Lean.toExpr (ts,p)

elab "iteratorRegrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorRegrow.lexAll body | throwError "unsupported iteratorRegrow token"
  let some p := IteratorRegrow.parse ts | throwError "unsupported iteratorRegrow script"
  return Lean.toExpr (ts,p)
