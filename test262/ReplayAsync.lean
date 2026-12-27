import ReplayBasis
import Test262Async
import Test262AsyncGen
import Test262AsyncClose
import Test262AsyncLet
import Test262AsyncHead
import Test262AsyncNull
import Test262AsyncTicks
import Test262AsyncForYield
import Test262PromiseMethod

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Async.lexAll body | throwError "unsupported async token"
  let some p := Async.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncGenSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncGen.lexAll body | throwError "unsupported async token"
  let some p := AsyncGen.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncCloseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncClose.lexAll body | throwError "unsupported async token"
  let some p := AsyncClose.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncLetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncLet.lexAll body | throwError "unsupported async token"
  let some p := AsyncLet.parse false ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncHeadSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncHead.lexAll body | throwError "unsupported async token"
  let some p := AsyncHead.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncNullSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncNull.lexAll body | throwError "unsupported async token"
  let some p := AsyncNull.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncTicksSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncTicks.lexAll body | throwError "unsupported async token"
  let some p := AsyncTicks.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncForYieldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncForYield.lexAll body | throwError "unsupported async token"
  let some p := AsyncForYield.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "promiseMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseMethod.lexAll body | throwError "unsupported Promise method token"
  let some p := PromiseMethod.parse ts | throwError "unsupported Promise method script"
  return Lean.toExpr (ts, p)
