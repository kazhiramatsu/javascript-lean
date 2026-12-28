import ReplayBasis
import Test262ClassRegExp
import Test262ClassBound
import Test262ClassNative
import Test262FunctionOrigin
import Test262ProtoRealm
import Test262ClassPrivateEval
import Test262ClassFactory
import Test262ClassEval
import Test262ClassFresh
import Test262ClassStamp
import Test262PrivateScope
import Test262PrivateGenerator
import Test262Inherited
import Test262Heritage
import Test262Field
import Test262Defaults

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "heritageSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Heritage.lexAll body | throwError "unsupported heritage token"
  let some p := Heritage.parse ts | throwError "unsupported heritage script"
  return Lean.toExpr (ts,p)

elab "fieldPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Fields.lexAll body | throwError "unsupported fieldProperties token"
  let some p := Classes.Fields.parse ts | throwError "unsupported fieldProperties script"
  return Lean.toExpr (ts,p)

elab "inheritedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := InheritedScripts.lexAll body | throwError "unsupported token"
  let some ss := InheritedScripts.parse ts | throwError "unsupported inherited callback program"
  return Lean.toExpr (ts, ss)

elab "privateGeneratorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.PrivateGenerator.lexAll body | throwError "unsupported privateGenerator token"
  let some p := Classes.PrivateGenerator.parse ts | throwError "unsupported privateGenerator script"
  return Lean.toExpr (ts,p)

elab "privateScopeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.PrivateScope.lexAll body | throwError "unsupported privateScope token"
  let some p := Classes.PrivateScope.parse ts | throwError "unsupported privateScope script"
  return Lean.toExpr (ts,p)

elab "defaultsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Defaults.lexAll body | throwError "unsupported defaults token"
  let some p := Defaults.parse ts | throwError "unsupported defaults script"
  return Lean.toExpr (ts,p)

elab "classStampSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Stamp.lexAll body | throwError "unsupported classStamp token"
  let some p := Classes.Stamp.parse ts | throwError "unsupported classStamp script"
  return Lean.toExpr (ts,p)

elab "classFreshSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Fresh.lexAll body | throwError "unsupported classFresh token"
  let some p := Classes.Fresh.parse ts | throwError "unsupported classFresh script"
  return Lean.toExpr (ts,p)

elab "classEvalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.FieldEval.lexAll body | throwError "unsupported classEval token"
  let some p := Classes.FieldEval.parse ts | throwError "unsupported classEval script"
  return Lean.toExpr (ts,p)

elab "classFactorySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Factory.lexAll body | throwError "unsupported classFactory token"
  let some p := Classes.Factory.parse ts | throwError "unsupported classFactory script"
  return Lean.toExpr (ts,p)

elab "classPrivateEvalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.PrivateEval.lexAll body | throwError "unsupported classPrivateEval token"
  let some p := Classes.PrivateEval.parse ts | throwError "unsupported classPrivateEval script"
  return Lean.toExpr (ts,p)

elab "protoRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProtoRealm.lexAll body | throwError "unsupported protoRealm token"
  let some p := ProtoRealm.parse ts | throwError "unsupported protoRealm script"
  return Lean.toExpr (ts,p)

elab "functionOriginSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionOrigin.lexAll body | throwError "unsupported functionOrigin token"
  let some p := FunctionOrigin.parse ts | throwError "unsupported functionOrigin script"
  return Lean.toExpr (ts,p)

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
