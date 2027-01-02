import ReplayBasis
import Test262TypedRABExhausted
import Test262TypedRABPrototype
import Test262TypedRABRestored
import Test262TypedRABBackward
import Test262TypedRABFloat
import Test262IteratorFloat
import FlowResizeFloatFile
import FlowResizeFloatTypedFile
import FlowResizeBackwardFile
import FlowResizeRestoredFile
import FlowResizePrototypeFile
import FlowResizeExhaustedFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedRABExhaustedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABExhausted.lexAll body | throwError "unsupported typedRABExhausted token"
  let some p := TypedRABExhausted.parse ts | throwError "unsupported typedRABExhausted script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedRABPrototypeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABPrototype.lexAll body | throwError "unsupported typedRABPrototype token"
  let some p := TypedRABPrototype.parse ts | throwError "unsupported typedRABPrototype script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedRABRestoredSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABRestored.lexAll body | throwError "unsupported typedRABRestored token"
  let some p := TypedRABRestored.parse ts | throwError "unsupported typedRABRestored script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedRABBackwardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABBackward.lexAll body | throwError "unsupported typedRABBackward token"
  let some p := TypedRABBackward.parse ts | throwError "unsupported typedRABBackward script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedRABFloatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABFloat.lexAll body | throwError "unsupported typedRABFloat token"
  let some p := TypedRABFloat.parse ts | throwError "unsupported typedRABFloat script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "iteratorFloatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorFloat.lexAll body | throwError "unsupported iteratorFloat token"
  let some p := IteratorFloat.parse ts | throwError "unsupported iteratorFloat script"
  return Lean.toExpr (ts,p)
