import ReplayBasis
import Test262ArrayCut
import Test262ResourceSymbolsProperties
import Test262ResourceSymbolsRealm
import Test262ResourceSymbols
import Test262ArrayRangeAbrupt
import Test262ResourceEffectOrder
import Test262ResourceEffectMoveAsync
import Test262ResourceEffectMove
import Test262ResourceEffectAsync
import Test262ResourceEffect
import Test262ArrayHook
import Test262ArrayBorrow
import Test262ArrayCopyOrder
import Test262ArrayCopy
import Test262ResourceTargetRealmCase
import Test262ResourceNewTarget
import Test262ArrayAt
import Test262ResourceReject
import Test262ResourceTurn
import Test262ArrayIncludes
import Test262ResourceInspect
import Test262ResourceIsConstructor
import Test262ResourceConstruct
import Test262ArrayHas
import Test262ResourceBrand
import Test262ResourceStack
import Test262ArrayProbes
import Test262ArrayOffset
import Test262ArrayNeedle
import Test262ArrayHost
import Test262ArrayEdge
import Test262ArrayBrands
import Test262AtomicsMetadata
import Test262EditionMetadata
import Test262ArrayLive
import Test262ResourceMetadata
import Test262ArrayCreated
import Test262ArrayFormals
import Test262ArrayHolder
import Test262ArrayDelete
import Test262ArrayBarrier
import Test262ArrayOrder
import Test262ArraySparse
import Test262ArrayZero
import Test262ArrayInherited
import Test262ArrayEffects
import Test262ArrayPrepare
import Test262ArrayThis
import Test262ArraySequence
import Test262ArrayPrimitive
import Test262ArraySizeOrder
import Test262ArraySize
import Test262ArrayLocked
import Test262ArrayOf
import Test262MethodBuiltin

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "methodBuiltinSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MethodBuiltin.lexAll body | throwError "unsupported methodBuiltin token"
  let some p := MethodBuiltin.parse ts | throwError "unsupported methodBuiltin script"
  return Lean.toExpr (ts,p)

elab "methodBuiltin26Snapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MethodBuiltin.lexAll body | throwError "unsupported methodBuiltin26 token"
  let some p := MethodBuiltin.parse ts | throwError "unsupported methodBuiltin26 script"
  return Lean.toExpr (ts,p)

elab "arrayOfSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayOf.lexAll body | throwError "unsupported arrayOf token"
  let some p := ArrayOf.parse ts | throwError "unsupported arrayOf script"
  return Lean.toExpr (ts,p)

elab "arrayOfHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayOf.lexAll body | throwError "unsupported arrayOfHelper token"
  let some p := ArrayOf.parse ts | throwError "unsupported arrayOfHelper script"
  return Lean.toExpr (ts,p)

elab "arrayLockedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayLocked.lexAll body | throwError "unsupported arrayLocked token"
  let some p := ArrayLocked.parse ts | throwError "unsupported arrayLocked script"
  return Lean.toExpr (ts,p)

elab "arrayLockedStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayLocked.lexAll body | throwError "unsupported arrayLockedStrict token"
  let some p := ArrayLocked.parse ts | throwError "unsupported arrayLockedStrict script"
  return Lean.toExpr (ts,p)

elab "arrayLockedSloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayLocked.lexAll body | throwError "unsupported arrayLockedSloppy token"
  let some p := ArrayLocked.parse ts | throwError "unsupported arrayLockedSloppy script"
  return Lean.toExpr (ts,p)

elab "arraySizeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySize.lexAll body | throwError "unsupported arraySize token"
  let some p := ArraySize.parse ts | throwError "unsupported arraySize script"
  return Lean.toExpr (ts,p)

elab "arraySizeRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySize.lexAll body | throwError "unsupported arraySizeRealm token"
  let some p := ArraySize.parse ts | throwError "unsupported arraySizeRealm script"
  return Lean.toExpr (ts,p)

elab "arraySizeOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySizeOrder.lexAll body | throwError "unsupported arraySizeOrder token"
  let some p := ArraySizeOrder.parse ts | throwError "unsupported arraySizeOrder script"
  return Lean.toExpr (ts,p)

elab "arraySizeOrderHintsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySizeOrder.lexAll body | throwError "unsupported arraySizeOrderHints token"
  let some p := ArraySizeOrder.parse ts | throwError "unsupported arraySizeOrderHints script"
  return Lean.toExpr (ts,p)

elab "arrayPrimitiveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayPrimitive.lexAll body | throwError "unsupported arrayPrimitive token"
  let some p := ArrayPrimitive.parse ts | throwError "unsupported arrayPrimitive script"
  return Lean.toExpr (ts,p)

elab "arraySequenceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySequence.lexAll body | throwError "unsupported arraySequence token"
  let some p := ArraySequence.parse ts | throwError "unsupported arraySequence script"
  return Lean.toExpr (ts,p)

elab "arraySequenceConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySequence.lexAll body | throwError "unsupported arraySequenceConstructor token"
  let some p := ArraySequence.parse ts | throwError "unsupported arraySequenceConstructor script"
  return Lean.toExpr (ts,p)

elab "arrayThisSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayThis.lexAll body | throwError "unsupported arrayThis token"
  let some p := ArrayThis.parse ts | throwError "unsupported arrayThis script"
  return Lean.toExpr (ts,p)

elab "arrayThisSloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayThis.lexAll body | throwError "unsupported arrayThisSloppy token"
  let some p := ArrayThis.parse ts | throwError "unsupported arrayThisSloppy script"
  return Lean.toExpr (ts,p)

elab "arrayPrepareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayPrepare.lexAll body | throwError "unsupported arrayPrepare token"
  let some p := ArrayPrepare.parse ts | throwError "unsupported arrayPrepare script"
  return Lean.toExpr (ts,p)

elab "arrayEffectsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayEffects.lexAll body | throwError "unsupported arrayEffects token"
  let some p := ArrayEffects.parse ts | throwError "unsupported arrayEffects script"
  return Lean.toExpr (ts,p)

elab "arrayInheritedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayInherited.lexAll body | throwError "unsupported arrayInherited token"
  let some p := ArrayInherited.parse ts | throwError "unsupported arrayInherited script"
  return Lean.toExpr (ts,p)

elab "arrayZeroSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayZero.lexAll body | throwError "unsupported arrayZero token"
  let some p := ArrayZero.parse ts | throwError "unsupported arrayZero script"
  return Lean.toExpr (ts,p)

elab "arraySparseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySparse.lexAll body | throwError "unsupported arraySparse token"
  let some p := ArraySparse.parse ts | throwError "unsupported arraySparse script"
  return Lean.toExpr (ts,p)

elab "arrayOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayOrder.lexAll body | throwError "unsupported arrayOrder token"
  let some p := ArrayOrder.parse ts | throwError "unsupported arrayOrder script"
  return Lean.toExpr (ts,p)

elab "arrayBarrierSloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayBarrier.lexAll body | throwError "unsupported arrayBarrierSloppy token"
  let some p := ArrayBarrier.parse ts | throwError "unsupported arrayBarrierSloppy script"
  return Lean.toExpr (ts,p)

elab "arrayDeleteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayDelete.lexAll body | throwError "unsupported arrayDelete token"
  let some p := ArrayDelete.parse ts | throwError "unsupported arrayDelete script"
  return Lean.toExpr (ts,p)

elab "arrayHolderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayHolder.lexAll body | throwError "unsupported arrayHolder token"
  let some p := ArrayHolder.parse ts | throwError "unsupported arrayHolder script"
  return Lean.toExpr (ts,p)

elab "arrayFormalsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayFormals.lexAll body | throwError "unsupported arrayFormals token"
  let some p := ArrayFormals.parse ts | throwError "unsupported arrayFormals script"
  return Lean.toExpr (ts,p)

elab "arrayCreatedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayCreated.lexAll body | throwError "unsupported arrayCreated token"
  let some p := ArrayCreated.parse ts | throwError "unsupported arrayCreated script"
  return Lean.toExpr (ts,p)

elab "resourceMetadataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ResourceMetadata.lexAll body | throwError "unsupported resourceMetadata token"
  let some p := ResourceMetadata.parse ts | throwError "unsupported resourceMetadata program"
  return Lean.toExpr (ts,p)

elab "arrayLiveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayLive.lexAll body | throwError "unsupported arrayLive token"
  let some p := ArrayLive.parse ts | throwError "unsupported arrayLive script"
  return Lean.toExpr (ts,p)

elab "editionMetadataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EditionMetadata.lexAll body | throwError "unsupported editionMetadata token"
  let some p := EditionMetadata.parse ts | throwError "unsupported editionMetadata program"
  return Lean.toExpr (ts,p)

elab "atomicsMetadataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicsMetadata.lexAll body | throwError "unsupported atomicsMetadata token"
  let some p := AtomicsMetadata.parse ts | throwError "unsupported atomicsMetadata program"
  return Lean.toExpr (ts,p)

elab "arrayBrandsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayBrands.lexAll body | throwError "unsupported arrayBrands token"
  let some p := ArrayBrands.parse ts | throwError "unsupported arrayBrands script"
  return Lean.toExpr (ts,p)

elab "arrayEdgeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayEdge.lexAll body | throwError "unsupported arrayEdge token"
  let some p := ArrayEdge.parse ts | throwError "unsupported arrayEdge script"
  return Lean.toExpr (ts,p)

elab "arrayEdgeCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayEdge.lexAll body | throwError "unsupported arrayEdgeCompare token"
  let some p := ArrayEdge.parse ts | throwError "unsupported arrayEdgeCompare script"
  return Lean.toExpr (ts,p)

elab "arrayHostSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayHost.lexAll body | throwError "unsupported arrayHost token"
  let some p := ArrayHost.parse ts | throwError "unsupported arrayHost script"
  return Lean.toExpr (ts,p)

elab "arrayNeedleSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayNeedle.lexAll body | throwError "unsupported arrayNeedle token"
  let some p := ArrayNeedle.parse ts | throwError "unsupported arrayNeedle script"
  return Lean.toExpr (ts,p)

elab "arrayOffsetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayOffset.lexAll body | throwError "unsupported arrayOffset token"
  let some p := ArrayOffset.parse ts | throwError "unsupported arrayOffset script"
  return Lean.toExpr (ts,p)

elab "arrayProbesSloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayProbes.lexAll body | throwError "unsupported arrayProbesSloppy token"
  let some p := ArrayProbes.parse ts | throwError "unsupported arrayProbesSloppy script"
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

elab "arrayHasSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayHas.lexAll body | throwError "unsupported arrayHas token"
  let some p := ArrayHas.parse ts | throwError "unsupported arrayHas script"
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

elab "arrayIncludesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayIncludes.lexAll body | throwError "unsupported arrayIncludes token"
  let some p := ArrayIncludes.parse ts | throwError "unsupported arrayIncludes script"
  return Lean.toExpr (ts,p)

elab "arrayIncludesCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayIncludes.lexAll body | throwError "unsupported arrayIncludesCompare token"
  let some p := ArrayIncludes.parse ts | throwError "unsupported arrayIncludesCompare script"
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

elab "arrayAtSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayAt.lexAll body | throwError "unsupported arrayAt token"
  let some p := ArrayAt.parse ts | throwError "unsupported arrayAt script"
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

elab "arrayCopySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayCopy.lexAll body | throwError "unsupported arrayCopy token"
  let some p := ArrayCopy.parse ts | throwError "unsupported arrayCopy script"
  return Lean.toExpr (ts,p)

elab "arrayCopyCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayCopy.lexAll body | throwError "unsupported arrayCopyCompare token"
  let some p := ArrayCopy.parse ts | throwError "unsupported arrayCopyCompare script"
  return Lean.toExpr (ts,p)

elab "arrayCopyOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayCopyOrder.lexAll body | throwError "unsupported arrayCopyOrder token"
  let some p := ArrayCopyOrder.parse ts | throwError "unsupported arrayCopyOrder script"
  return Lean.toExpr (ts,p)

elab "arrayBorrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayBorrow.lexAll body | throwError "unsupported arrayBorrow token"
  let some p := ArrayBorrow.parse ts | throwError "unsupported arrayBorrow script"
  return Lean.toExpr (ts,p)

elab "arrayBorrowCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayBorrow.lexAll body | throwError "unsupported arrayBorrowCompare token"
  let some p := ArrayBorrow.parse ts | throwError "unsupported arrayBorrowCompare script"
  return Lean.toExpr (ts,p)

elab "arrayHookSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayHook.lexAll body | throwError "unsupported arrayHook token"
  let some p := ArrayHook.parse ts | throwError "unsupported arrayHook script"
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

elab "arrayRangeAbruptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayRangeAbrupt.lexAll body | throwError "unsupported arrayRangeAbrupt token"
  let some p := ArrayRangeAbrupt.parse ts | throwError "unsupported arrayRangeAbrupt script"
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

elab "arrayCutSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayCut.lexAll body | throwError "unsupported arrayCut token"
  let some p := ArrayCut.parse ts | throwError "unsupported arrayCut script"
  return Lean.toExpr (ts,p)
