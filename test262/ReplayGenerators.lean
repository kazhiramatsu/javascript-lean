import ReplayBasis
import JModelYieldDelegateFile
import JModelAsyncFactoryFile
import JModelAsyncConstructor
import Test262AsyncIntrinsic
import Test262AsyncFactory
import Test262AsyncMeta
import Test262ErrorFamily
import Test262GeneratorMeta
import Test262GeneratorControl
import Test262YieldSpread
import Test262YieldDelegate
import Test262GeneratorMethod
import FlowGeneratorMethodFile
import FlowGeneratorMetaFile
import FlowAsyncMetaFile
import FlowClassYieldSpreadFile
import FlowGeneratorControlFile
import FlowErrorFamilyFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncMetaSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncMeta.lexAll body | throwError "unsupported asyncMeta token"
  let some p := AsyncMeta.parse ts | throwError "unsupported asyncMeta script"
  return Lean.toExpr (ts,p)

elab "generatorMetaSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GeneratorMeta.lexAll body | throwError "unsupported generatorMeta token"
  let some p := GeneratorMeta.parse ts | throwError "unsupported generatorMeta script"
  return Lean.toExpr (ts,p)

elab "generatorControlSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GeneratorControl.lexAll body | throwError "unsupported generatorControl token"
  let some p := GeneratorControl.parse ts | throwError "unsupported generatorControl script"
  return Lean.toExpr (ts,p)

elab "yieldSpreadSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := YieldSpread.lexAll body | throwError "unsupported yieldSpread token"
  let some p := YieldSpread.parse ts | throwError "unsupported yieldSpread script"
  return Lean.toExpr (ts,p)

elab "yieldDelegateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := YieldDelegate.lexAll body | throwError "unsupported yieldDelegate token"
  let some p := YieldDelegate.parse ts | throwError "unsupported yieldDelegate script"
  return Lean.toExpr (ts,p)

elab "generatorMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GeneratorMethod.lexAll body | throwError "unsupported generatorMethod token"
  let some p := GeneratorMethod.parse ts | throwError "unsupported generatorMethod script"
  return Lean.toExpr (ts,p)

elab "errorFamilySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErrorFamily.lexAll body | throwError "unsupported errorFamily token"
  let some p := ErrorFamily.parse ts | throwError "unsupported errorFamily script"
  return Lean.toExpr (ts,p)

elab "asyncFactorySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncFactory.lexAll body | throwError "unsupported asyncFactory token"
  let some p := AsyncFactory.parse ts | throwError "unsupported asyncFactory script"
  return Lean.toExpr (ts,p)

elab "asyncIntrinsicSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncConstruct.lexAll body | throwError "unsupported intrinsic token"
  return Lean.toExpr ts
