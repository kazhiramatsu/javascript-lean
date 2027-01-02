import ReplayBasis
import JModelIteratorConcatStepsFile
import Test262IteratorConcatSteps

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "iteratorConcatStepsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorConcatSteps.lexAll body | throwError "unsupported iteratorConcatSteps token"
  let some p := IteratorConcatSteps.parse ts | throwError "unsupported iteratorConcatSteps script"
  return Lean.toExpr (ts,p)
