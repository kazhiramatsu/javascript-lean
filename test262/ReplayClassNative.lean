import ReplayBasis
import Test262ClassRegExp
import Test262ClassBound
import Test262ClassNative

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "classNativeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassNative.lexAll body | throwError "unsupported classNative token"
  let some p := ClassNative.parse ts | throwError "unsupported classNative script"
  return Lean.toExpr (ts,p)

elab "classNativeTypedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassNative.lexAll body | throwError "unsupported classNativeTyped token"
  let some p := ClassNative.parse ts | throwError "unsupported classNativeTyped script"
  return Lean.toExpr (ts,p)

elab "classBoundSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassBound.lexAll body | throwError "unsupported classBound token"
  let some p := ClassBound.parse ts | throwError "unsupported classBound script"
  return Lean.toExpr (ts,p)

elab "classRegExpSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassRegExp.lexAll body | throwError "unsupported classRegExp token"
  let some p := ClassRegExp.parse ts | throwError "unsupported classRegExp script"
  return Lean.toExpr (ts,p)

elab "classRegExpPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassRegExp.lexAll body | throwError "unsupported classRegExpProperties token"
  let some p := ClassRegExp.parse ts | throwError "unsupported classRegExpProperties script"
  return Lean.toExpr (ts,p)
