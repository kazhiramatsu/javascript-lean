import ReplayBasis
import Test262PromiseTry
import Test262AsyncPromiseTry
import Test262AsyncPromiseMixed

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
