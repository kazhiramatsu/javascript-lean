import ReplayBasis
import JModelResourceFile
import Test262ResourceSymbolsProperties
import Test262ResourceSymbolsRealm
import Test262ResourceSymbols
import Test262ResourceEffectOrder
import Test262ResourceEffectMoveAsync
import Test262ResourceEffectMove
import Test262ResourceEffectAsync
import Test262ResourceEffect
import Test262ResourceTargetRealmCase
import Test262ResourceNewTarget
import Test262ResourceReject
import Test262ResourceTurn
import Test262ResourceInspect
import Test262ResourceIsConstructor
import Test262ResourceConstruct
import Test262ResourceBrand
import Test262ResourceStack
import Test262ResourceMetadata
import FlowTemporalPropertyResource

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "resourceMetadataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceMetadata.lexAll body | throwError "unsupported resourceMetadata token"
  let some p := ResourceMetadata.parse ts | throwError "unsupported resourceMetadata program"
  return Lean.toExpr (ts,p)

elab "resourceStackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceStack.lexAll body | throwError "unsupported resourceStack token"
  let some p := ResourceStack.parse ts | throwError "unsupported resourceStack program"
  return Lean.toExpr (ts,p)

elab "resourceBrandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceBrand.lexAll body | throwError "unsupported resourceBrand token"
  let some p := ResourceBrand.parse ts | throwError "unsupported resourceBrand program"
  return Lean.toExpr (ts,p)

elab "resourceConstructSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceConstruct.lexAll body | throwError "unsupported resourceConstruct token"
  let some p := ResourceConstruct.parse ts | throwError "unsupported resourceConstruct program"
  return Lean.toExpr (ts,p)

elab "resourceIsConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceIsConstructor.lexAll body | throwError "unsupported resourceIsConstructor token"
  let some p := ResourceIsConstructor.parse ts | throwError "unsupported resourceIsConstructor program"
  return Lean.toExpr (ts,p)

elab "resourceInspectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceInspect.lexAll body | throwError "unsupported resourceInspect token"
  let some p := ResourceInspect.parse ts | throwError "unsupported resourceInspect program"
  return Lean.toExpr (ts,p)

elab "resourceTurnSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceTurn.lexAll body | throwError "unsupported resourceTurn token"
  let some p := ResourceTurn.parse ts | throwError "unsupported resourceTurn program"
  return Lean.toExpr (ts,p)

elab "resourceRejectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceReject.lexAll body | throwError "unsupported resourceReject token"
  let some p := ResourceReject.parse ts | throwError "unsupported resourceReject program"
  return Lean.toExpr (ts,p)

elab "resourceNewTargetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceNewTarget.lexAll body | throwError "unsupported resourceNewTarget token"
  let some p := ResourceNewTarget.parse ts | throwError "unsupported resourceNewTarget program"
  return Lean.toExpr (ts,p)

elab "resourceTargetRealmCaseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceTargetRealmCase.lexAll body | throwError "unsupported resourceTargetRealmCase token"
  let some p := ResourceTargetRealmCase.parse ts | throwError "unsupported resourceTargetRealmCase program"
  return Lean.toExpr (ts,p)

elab "resourceEffectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceEffect.lexAll body | throwError "unsupported resourceEffect token"
  let some p := ResourceEffect.parse ts | throwError "unsupported resourceEffect program"
  return Lean.toExpr (ts,p)

elab "resourceEffectAsyncSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceEffectAsync.lexAll body | throwError "unsupported resourceEffectAsync token"
  let some p := ResourceEffectAsync.parse ts | throwError "unsupported resourceEffectAsync program"
  return Lean.toExpr (ts,p)

elab "resourceEffectMoveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceEffectMove.lexAll body | throwError "unsupported resourceEffectMove token"
  let some p := ResourceEffectMove.parse ts | throwError "unsupported resourceEffectMove program"
  return Lean.toExpr (ts,p)

elab "resourceEffectMoveAsyncSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceEffectMoveAsync.lexAll body | throwError "unsupported resourceEffectMoveAsync token"
  let some p := ResourceEffectMoveAsync.parse ts | throwError "unsupported resourceEffectMoveAsync program"
  return Lean.toExpr (ts,p)

elab "resourceEffectOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceEffectOrder.lexAll body | throwError "unsupported resourceEffectOrder token"
  let some p := ResourceEffectOrder.parse ts | throwError "unsupported resourceEffectOrder program"
  return Lean.toExpr (ts,p)

elab "resourceSymbolsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceSymbols.lexAll body | throwError "unsupported resourceSymbols token"
  let some p := ResourceSymbols.parse ts | throwError "unsupported resourceSymbols program"
  return Lean.toExpr (ts,p)

elab "resourceSymbolsRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceSymbolsRealm.lexAll body | throwError "unsupported resourceSymbolsRealm token"
  let some p := ResourceSymbolsRealm.parse ts | throwError "unsupported resourceSymbolsRealm program"
  return Lean.toExpr (ts,p)

elab "resourceSymbolsPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceSymbolsProperties.lexAll body | throwError "unsupported resourceSymbolsProperties token"
  let some p := ResourceSymbolsProperties.parse ts | throwError "unsupported resourceSymbolsProperties program"
  return Lean.toExpr (ts,p)
