import ReplayBasis
import Test262AsyncDelegate
import Test262AsyncReject
import Test262AsyncParams
import Test262AsyncParamThrow
import FlowAsyncDelegateFile
import FlowAsyncParamsFile
import FlowAsyncParamsThrow
import FlowAsyncRejectFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncDelegateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncDelegate.lexAll body | throwError "unsupported async token"
  let some p := AsyncDelegate.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncRejectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncReject.lexAll body | throwError "unsupported async token"
  let some p := AsyncReject.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncParamsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncParams.lexAll body | throwError "unsupported async token"
  let some p := AsyncParams.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncParamThrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncParamThrow.lexAll body | throwError "unsupported async token"
  let some p := AsyncParamThrow.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)
