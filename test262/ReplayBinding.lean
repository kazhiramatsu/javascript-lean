import ReplayBasis
import Test262BindingCorrect
import Test262WriteCorrect
import Test262YieldCorrect
import Test262LoopExit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "bindingSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Destructuring.lexAll body | throwError "unsupported binding token"
  let some p := Destructuring.parse ts | throwError "unsupported binding script"
  return Lean.toExpr (ts, p)

elab "bindingSharedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Destructuring.lexAll body | throwError "unsupported binding token"
  let some p := Destructuring.parse ts | throwError "unsupported binding script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts, p))

elab "writeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Destructuring.Write.lexAll body | throwError "unsupported target token"
  let some p := Destructuring.Write.parse ts | throwError "unsupported assignment pattern"
  return Lean.toExpr (ts,p)

elab "yieldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Destructuring.Write.lexAll body | throwError "unsupported generator token"
  let some task := Destructuring.Yielding.parse ts | throwError "unsupported generator program"
  return Lean.toExpr (ts,task)

elab "loopExitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Destructuring.lexAll body | throwError "unsupported loop token"
  let some p := Destructuring.LoopExit.parse ts | throwError "unsupported loop return"
  return Lean.toExpr (ts,p)
