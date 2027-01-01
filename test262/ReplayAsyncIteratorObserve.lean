import ReplayBasis
import Test262AsyncIteratorObserve
import Test262AsyncIteratorNames
import FlowAsyncIteratorObserveFile
import FlowAsyncIteratorNamesFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncIteratorObserveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorObserve.lexAll body | throwError "unsupported asyncIteratorObserve token"
  let some p := AsyncIteratorObserve.parse ts | throwError "unsupported asyncIteratorObserve script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorNamesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorNames.lexAll body | throwError "unsupported asyncIteratorNames token"
  let some p := AsyncIteratorNames.parse ts | throwError "unsupported asyncIteratorNames script"
  return Lean.toExpr (ts,p)
