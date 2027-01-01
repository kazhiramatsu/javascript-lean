import ReplayBasis
import Test262PromiseFlow
import Test262PromiseBarrier
import Test262PromiseCallable
import Test262PromiseExecutor
import Test262PromiseTryBoundary
import Test262PromiseStatic
import Test262PromiseTry
import Test262AsyncPromiseTry
import Test262AsyncPromiseMixed
import FlowPromiseCallableFile
import FlowPromiseBarrierFile
import FlowPromiseExecutorFile
import FlowPromiseTryFile
import FlowPromiseStaticFile
import FlowAsyncPromiseTryFile
import FlowPromiseStaticRejected
import FlowAsyncPromiseMixedFile
import FlowPromiseFlowFile
import FlowPromiseFlowRejected

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncPromiseMixedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseMixed.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseMixed.parse false ts | throwError "unsupported Promise reaction aggregation script"
  return Lean.toExpr (ts, p)

elab "asyncPromiseMixedHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseMixed.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseMixed.parse true ts | throwError "unsupported Promise reaction aggregation script"
  return Lean.toExpr (ts, p)

elab "asyncPromiseTrySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseTry.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseTry.parse false ts | throwError "unsupported Promise try script"
  return Lean.toExpr (ts, p)

elab "asyncPromiseTryArgsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseTry.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseTry.parse true ts | throwError "unsupported Promise try script"
  return Lean.toExpr (ts, p)

elab "promiseTrySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseTry.lexAll body | throwError "unsupported token"
  let some p := PromiseTry.parse ts | throwError "unsupported Promise.try construction"
  return Lean.toExpr (ts, p)

elab "promiseStaticSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseStatic.lexAll body | throwError "unsupported token"
  let some p := PromiseStatic.parse ts | throwError "unsupported static Promise operation"
  return Lean.toExpr (ts, p)

elab "promiseEditionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseTry.lexAll body | throwError "unsupported version probe"
  let some (k,[]) := PromiseTry.Boundary.read ts | throwError "incomplete version probe"
  return Lean.toExpr (ts,k)

elab "promiseExecutorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseExecutor.lexAll body | throwError "unsupported token"
  let some p := PromiseExecutor.parse ts | throwError "unsupported Promise capability executor"
  return Lean.toExpr (ts, p)

elab "promiseCallableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseCallable.lexAll body | throwError "unsupported token"
  let some p := PromiseCallable.parse ts | throwError "unsupported Promise callback inspection"
  return Lean.toExpr (ts, p)

elab "promiseBarrierSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseBarrier.lexAll body | throwError "unsupported token"
  let some p := PromiseBarrier.parse ts | throwError "unsupported Promise element callback client"
  return Lean.toExpr (ts, p)

elab "promiseFlowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseFlow.lexAll body | throwError "unsupported token"
  let some p := PromiseFlow.parse ts | throwError "unsupported synchronous combinator operation"
  return Lean.toExpr (ts, p)
