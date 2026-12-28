import ReplayBasis
import Test262AsyncIteratorTwin
import Test262AsyncIteratorIsolation
import Test262AsyncIteratorNames
import Test262AsyncIteratorObserve
import Test262AsyncIteratorConstruct
import Test262AsyncIteratorMap
import Test262AsyncIteratorThenable
import Test262AsyncIteratorWait
import Test262AsyncIteratorClose
import Test262AsyncIteratorReject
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

elab "asyncIteratorRejectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorReject.lexAll body | throwError "unsupported asyncIteratorReject token"
  let some p := AsyncIteratorReject.parse ts | throwError "unsupported asyncIteratorReject script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorCloseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorClose.lexAll body | throwError "unsupported asyncIteratorClose token"
  let some p := AsyncIteratorClose.parse ts | throwError "unsupported asyncIteratorClose script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorWaitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorWait.lexAll body | throwError "unsupported asyncIteratorWait token"
  let some p := AsyncIteratorWait.parse ts | throwError "unsupported asyncIteratorWait script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorThenableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorThenable.lexAll body | throwError "unsupported asyncIteratorThenable token"
  let some p := AsyncIteratorThenable.parse ts | throwError "unsupported asyncIteratorThenable script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorThenableValuesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorThenable.lexAll body | throwError "unsupported asyncIteratorThenableValues token"
  let some p := AsyncIteratorThenable.parse ts | throwError "unsupported asyncIteratorThenableValues script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorFinallySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorThenable.lexAll body | throwError "unsupported asyncIteratorFinally token"
  let some p := AsyncIteratorThenable.parse ts | throwError "unsupported asyncIteratorFinally script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorMapSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorMap.lexAll body | throwError "unsupported asyncIteratorMap token"
  let some p := AsyncIteratorMap.parse ts | throwError "unsupported asyncIteratorMap script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorMapCounterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorMap.lexAll body | throwError "unsupported asyncIteratorMapCounter token"
  let some p := AsyncIteratorMap.parse ts | throwError "unsupported asyncIteratorMapCounter script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorMapValuesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorMap.lexAll body | throwError "unsupported asyncIteratorMapValues token"
  let some p := AsyncIteratorMap.parse ts | throwError "unsupported asyncIteratorMapValues script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorConstructSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorConstruct.lexAll body | throwError "unsupported asyncIteratorConstruct token"
  let some p := AsyncIteratorConstruct.parse ts | throwError "unsupported asyncIteratorConstruct script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorConstructValuesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorConstruct.lexAll body | throwError "unsupported asyncIteratorConstructValues token"
  let some p := AsyncIteratorConstruct.parse ts | throwError "unsupported asyncIteratorConstructValues script"
  return Lean.toExpr (ts,p)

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

elab "asyncIteratorIsolationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorIsolation.lexAll body | throwError "unsupported asyncIteratorIsolation token"
  let some p := AsyncIteratorIsolation.parse ts | throwError "unsupported asyncIteratorIsolation script"
  return Lean.toExpr (ts,p)

elab "asyncIteratorTwinSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncIteratorTwin.lexAll body | throwError "unsupported asyncIteratorTwin token"
  let some p := AsyncIteratorTwin.parse ts | throwError "unsupported asyncIteratorTwin script"
  return Lean.toExpr (ts,p)
