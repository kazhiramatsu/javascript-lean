import ReplayBasis
import JModelEnumerationFile
import Test262EnumerateTraps
import Test262EnumerateProxy
import Test262Enumerate
import Test262IntrinsicVerify
import Test262IntrinsicType
import Test262IntrinsicIntegrity
import Test262IntrinsicOwn
import Test262OwnCheck
import Test262WithScopeTail
import Test262WithScope
import Test262ProxyWith
import Test262ProxyPrototype
import Test262ProxyCall
import Test262ProxyCreate
import Test262ProxyEffects
import Test262ProxyOrigin
import FlowIntrinsicOwnFile
import FlowIntrinsicTypeFile
import FlowIntrinsicVerifyFile
import FlowIntrinsicIntegrityFile
import FlowOwnCheckFile
import FlowClassProxyOriginFile
import FlowClassTrapFile
import FlowClassProxyNewFile
import FlowClassProxyLinkFile
import FlowClassTrapFrameFile
import FlowClassWithFile
import FlowWithScopeFile
import FlowWithScopeTailFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "proxyOriginSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyOrigin.lexAll body | throwError "unsupported proxyOrigin token"
  let some p := ProxyOrigin.parse ts | throwError "unsupported proxyOrigin script"
  return Lean.toExpr (ts,p)

elab "proxyEffectsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyEffects.lexAll body | throwError "unsupported proxyEffects token"
  let some p := ProxyEffects.parse ts | throwError "unsupported proxyEffects script"
  return Lean.toExpr (ts,p)

elab "proxyCreateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyCreate.lexAll body | throwError "unsupported proxyCreate token"
  let some p := ProxyCreate.parse ts | throwError "unsupported proxyCreate script"
  return Lean.toExpr (ts,p)

elab "proxyCallSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyCall.lexAll body | throwError "unsupported proxyCall token"
  let some p := ProxyCall.parse ts | throwError "unsupported proxyCall script"
  return Lean.toExpr (ts,p)

elab "proxyPrototypeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyPrototype.lexAll body | throwError "unsupported proxyPrototype token"
  let some p := ProxyPrototype.parse ts | throwError "unsupported proxyPrototype script"
  return Lean.toExpr (ts,p)

elab "proxyWithSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyWith.lexAll body | throwError "unsupported proxyWith token"
  let some p := ProxyWith.parse ts | throwError "unsupported proxyWith script"
  return Lean.toExpr (ts,p)

elab "withScopeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WithScope.lexAll body | throwError "unsupported withScope token"
  let some p := WithScope.parse ts | throwError "unsupported withScope script"
  return Lean.toExpr (ts,p)

elab "withScopeTailSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := WithScope.lexAll body | throwError "unsupported withScopeTail token"
  let some p := WithScope.parse ts | throwError "unsupported withScopeTail script"
  return Lean.toExpr (ts,p)

elab "ownCheckSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := OwnCheck.lexAll body | throwError "unsupported ownCheck token"
  let some p := OwnCheck.parse ts | throwError "unsupported ownCheck script"
  return Lean.toExpr (ts,p)

elab "intrinsicOwnSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntrinsicOwn.lexAll body | throwError "unsupported intrinsicOwn token"
  let some p := IntrinsicOwn.parse ts | throwError "unsupported intrinsicOwn script"
  return Lean.toExpr (ts,p)

elab "intrinsicIntegritySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntrinsicIntegrity.lexAll body | throwError "unsupported intrinsicIntegrity token"
  let some p := IntrinsicIntegrity.parse ts | throwError "unsupported intrinsicIntegrity script"
  return Lean.toExpr (ts,p)

elab "intrinsicTypeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntrinsicType.lexAll body | throwError "unsupported intrinsicType token"
  let some p := IntrinsicType.parse ts | throwError "unsupported intrinsicType script"
  return Lean.toExpr (ts,p)

elab "intrinsicVerifySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntrinsicVerify.lexAll body | throwError "unsupported intrinsicVerify token"
  let some p := IntrinsicVerify.parse ts | throwError "unsupported intrinsicVerify script"
  return Lean.toExpr (ts,p)

elab "enumerateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Enumerate.lexAll body | throwError "unsupported enumerate token"
  let some p := Enumerate.parse ts | throwError "unsupported enumerate script"
  return Lean.toExpr (ts,p)

elab "enumerateProxySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EnumerateProxy.lexAll body | throwError "unsupported enumerate token"
  let some p := EnumerateProxy.parse ts | throwError "unsupported enumerate script"
  return Lean.toExpr (ts,p)

elab "enumerateTrapsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EnumerateTraps.lexAll body | throwError "unsupported enumerateTraps token"
  let some p := EnumerateTraps.parse ts | throwError "unsupported enumerateTraps script"
  return Lean.toExpr (ts,p)
