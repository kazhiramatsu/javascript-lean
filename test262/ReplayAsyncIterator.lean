import ReplayBasis
import Test262AsyncIteratorCopy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncIteratorCopySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorCopy.lexAll body | throwError "unsupported asyncIteratorCopy token"
  let some p := AsyncIteratorCopy.parse ts | throwError "unsupported asyncIteratorCopy script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorCopyValuesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorCopy.lexAll body | throwError "unsupported asyncIteratorCopyValues token"
  let some p := AsyncIteratorCopy.parse ts | throwError "unsupported asyncIteratorCopyValues script"
  return Lean.toExpr (ts,p)
