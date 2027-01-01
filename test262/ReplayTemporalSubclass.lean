import ReplayBasis
import Test262TemporalSubclass
import FlowTemporalSubclassFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalSubclassSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalSubclass.lexAll body | throwError "unsupported temporalSubclass token"
  let some p := TemporalSubclass.parse ts | throwError "unsupported temporalSubclass program"
  return Lean.toExpr (ts,p)
