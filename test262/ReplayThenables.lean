import ReplayBasis
import Test262AsyncThenable
import Test262AsyncPromiseResolve
import Test262AsyncPromiseOrder
import FlowAsyncPromiseOrderFile
import FlowAsyncPromiseResolveFile
import FlowAsyncThenableFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncThenableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncThenable.lexAll body | throwError "unsupported async token"
  let some p := AsyncThenable.parse false ts | throwError "unsupported Promise thenable client"
  return Lean.toExpr (ts, p)

elab "asyncPromiseResolveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseResolve.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseResolve.parse false ts | throwError "unsupported Promise resolver assignment"
  return Lean.toExpr (ts, p)

elab "asyncPromiseOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseOrder.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseOrder.parse false ts | throwError "unsupported Promise order client"
  return Lean.toExpr (ts, p)

elab "asyncPromiseOrderCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseOrder.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseOrder.parse true ts | throwError "unsupported Promise order client"
  return Lean.toExpr (ts, p)

elab "asyncThenableHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncThenable.lexAll body | throwError "unsupported async token"
  let some p := AsyncThenable.parse true ts | throwError "unsupported Promise thenable client"
  return Lean.toExpr (ts, p)

elab "asyncPromiseResolveHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseResolve.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseResolve.parse true ts | throwError "unsupported Promise resolver assignment"
  return Lean.toExpr (ts, p)
