import ReplayBasis
import JModelArraySortRatings
import Test262ArrayRatings

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayRatingsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some src := ArrayRatings.Propose.input body | throwError "unsupported arrayRatings source"
  unless src.body == body do throwError "arrayRatings source mismatch"
  let .ok ts := ArrayRatings.lexAll src.tail | throwError "unsupported arrayRatings token"
  let some p := ArrayRatings.parse ts | throwError "unsupported arrayRatings script"
  return Lean.toExpr (src,ts,p)
