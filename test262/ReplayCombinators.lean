import ReplayBasis
import Test262AsyncPromiseIter
import Test262AsyncPromiseInvoke
import Test262AsyncPromiseDispatch
import FlowAsyncPromiseIterFile
import FlowAsyncPromiseDispatchFile
import FlowAsyncPromiseInvokeFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncPromiseIterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseIter.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseIter.parse ts | throwError "unsupported Promise iterator client"
  return Lean.toExpr (ts, p)

elab "asyncPromiseInvokeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseInvoke.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseInvoke.parse ts | throwError "unsupported Promise invocation client"
  return Lean.toExpr (ts, p)

elab "asyncPromiseDispatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseDispatch.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseDispatch.parse ts | throwError "unsupported Promise dispatch client"
  return Lean.toExpr (ts, p)
