import ReplayBasis
import Test262PromiseTail
import Test262PromiseIdentity
import Test262PromiseFollow
import Test262PromiseBirth
import Test262PromiseSurface
import Test262PromiseLift
import Test262AsyncPromiseCapability
import Test262AsyncPromiseFinally
import Test262AsyncPromisePrototype
import Test262AsyncPromiseInputs
import Test262AsyncPromiseReaction
import FlowAsyncPromiseInputsFile
import FlowAsyncPromiseReactionFile
import FlowAsyncPromiseCapabilityFile
import FlowAsyncPromiseFinallyFile
import FlowAsyncPromisePrototypeFile
import FlowPromiseLiftFile
import FlowPromiseSurfaceFile
import FlowPromiseBirthFile
import FlowPromiseFollowFile
import FlowPromiseIdentityFile
import FlowPromiseIdentityRejected
import FlowPromiseTailFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncPromisePrototypeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromisePrototype.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromisePrototype.parse ts | throwError "unsupported Promise combinator arguments"
  return Lean.toExpr (ts, p)

elab "asyncPromiseInputsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseInputs.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseInputs.parse false ts | throwError "unsupported Promise combinator arguments"
  return Lean.toExpr (ts, p)

elab "asyncPromiseReactionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseReaction.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseReaction.parse false ts | throwError "unsupported Promise reaction client"
  return Lean.toExpr (ts, p)

elab "asyncPromiseInputsHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseInputs.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseInputs.parse true ts | throwError "unsupported Promise combinator arguments"
  return Lean.toExpr (ts, p)

elab "asyncPromiseReactionHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseReaction.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseReaction.parse true ts | throwError "unsupported Promise reaction client"
  return Lean.toExpr (ts, p)

elab "asyncPromiseFinallySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseFinally.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseFinally.parse false ts | throwError "unsupported Promise cleanup script"
  return Lean.toExpr (ts, p)

elab "asyncPromiseFinallyConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseFinally.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseFinally.parse true ts | throwError "unsupported Promise cleanup script"
  return Lean.toExpr (ts, p)

elab "asyncPromiseCapabilitySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncPromiseCapability.lexAll body | throwError "unsupported async token"
  let some p := AsyncPromiseCapability.parse ts | throwError "unsupported Promise capability"
  return Lean.toExpr (ts, p)

elab "promiseLiftSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseLift.lexAll body | throwError "unsupported token"
  let some p := PromiseLift.parse ts | throwError "unsupported Promise prototype operation"
  return Lean.toExpr (ts, p)

elab "promiseSurfaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseSurface.lexAll body | throwError "unsupported token"
  let some p := PromiseSurface.parse ts | throwError "unsupported Promise surface inspection"
  return Lean.toExpr (ts, p)

elab "promiseBirthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseBirth.lexAll body | throwError "unsupported token"
  let some p := PromiseBirth.parse ts | throwError "unsupported Promise constructor client"
  return Lean.toExpr (ts, p)

elab "promiseFollowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseFollow.lexAll body | throwError "unsupported token"
  let some p := PromiseFollow.parse ts | throwError "unsupported Promise capability client"
  return Lean.toExpr (ts, p)

elab "promiseIdentitySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseIdentity.lexAll body | throwError "unsupported token"
  let some p := PromiseIdentity.parse ts | throwError "unsupported Promise identity script"
  return Lean.toExpr (ts, p)

elab "promiseTailSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseTail.lexAll body | throwError "unsupported token"
  let some p := PromiseTail.parse ts | throwError "unsupported Promise tail script"
  return Lean.toExpr (ts, p)
