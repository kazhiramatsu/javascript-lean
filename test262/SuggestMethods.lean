import Test262MethodConstructors
import Test262MethodBuiltin
import Test262ArrayOf
import Test262ArrayLocked
import Test262ArraySize
import Test262ArraySizeOrder
import Test262ArrayPrimitive
import Test262ArraySequence
import Test262ArrayThis
import Test262ArrayPrepare
import Test262ArrayEffects
import Test262ArrayInherited
import Test262ArrayZero
import Test262ArraySparse
import Test262ArrayOrder
import Test262ArrayBarrier
import Test262ArrayDelete
import Test262ArrayHolder
import Test262ArrayFormals
import Test262ArrayCreated
import Test262ResourceMetadata
import Test262ArrayLive
import Test262EditionMetadata
import Test262AtomicsMetadata
import Test262ArrayBrands
import Test262ArrayEdge
import Test262ArrayHost
import Test262ArrayNeedle
import Test262ArrayOffset
import Test262ArrayProbes
import Test262ResourceStack
import Test262ResourceBrand
import Test262ArrayHas
import Test262ResourceConstruct
import Test262ResourceIsConstructor
import Test262ResourceInspect
import Test262ArrayIncludes
import Test262ResourceTurn
import Test262ResourceReject
import Test262ArrayAt
import Test262ResourceNewTarget
import Test262ResourceTargetRealmCase
import Test262ArrayCopy
import Test262ArrayCopyOrder
import Test262ArrayBorrow
import Test262ArrayHook
import Test262ResourceEffect
import Test262ResourceEffectAsync
import Test262ResourceEffectMove
import Test262ResourceEffectMoveAsync
import Test262ResourceEffectOrder
import Test262ArrayRangeAbrupt
import Test262ResourceSymbols
import Test262ResourceSymbolsRealm
import Test262ResourceSymbolsProperties
import Test262ArrayCut
import Test262ArrayFlat
import Test262ArrayFlatSpecies
import Test262Suppression
import Test262SuppressionProperties
import Test262SuppressionConstructor
import Test262SuppressionRealmCase
import Test262ArrayFlatProxy
import Test262ArrayFlatLike
import Test262ArrayFlatTyped
import Test262ArrayAlphabet
import Test262ArrayRatings
import Test262ArraySortInvalid
import Test262ArraySortHooks
import Test262ArrayConcatItems
import Test262ArrayConcatProxy
import Test262ArrayConcatCreate
import Test262ArrayConcatClass
import Test262ArrayConcatAccess
import Test262ArrayConcatProto
import Test262ArrayConcatSparse
import Lean.Data.Json

/- Select only the closed array and method profiles here. The proof worker
rechecks the original source independently of this selector. -/
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["arrayOf"] | ["arrayOfHelper"] => do
    guard (headerOK header)
    let .ok ts := ArrayOf.lexAll body | none
    let p ← ArrayOf.parse ts
    guard (ArrayOf.verify (kind == "arrayOfHelper") p)
    return kind
  | ["arrayLocked"] | ["arrayLockedStrict"] | ["arrayLockedSloppy"] => do
    guard (headerOK header)
    let .ok ts := ArrayLocked.lexAll body | none
    let p ← ArrayLocked.parse ts
    let mode := if kind == "arrayLocked" then none else some (kind == "arrayLockedStrict")
    guard (ArrayLocked.verify mode p)
    return kind
  | ["arraySize"] | ["arraySizeRealm"] => do
    guard (headerOK header)
    let .ok ts := ArraySize.lexAll body | none
    let p ← ArraySize.parse ts
    guard (ArraySize.verify (kind == "arraySizeRealm") p)
    return kind
  | ["arraySizeOrder"] | ["arraySizeOrderHints"] => do
    guard (headerOK header)
    let .ok ts := ArraySizeOrder.lexAll body | none
    let p ← ArraySizeOrder.parse ts
    guard (ArraySizeOrder.verify (kind == "arraySizeOrderHints") p)
    return kind
  | ["arrayPrimitive"] => do
    guard (headerOK header)
    let .ok ts := ArrayPrimitive.lexAll body | none
    let p ← ArrayPrimitive.parse ts
    guard (ArrayPrimitive.verify false p)
    return kind
  | ["arraySequence"] | ["arraySequenceConstructor"] => do
    guard (headerOK header)
    let .ok ts := ArraySequence.lexAll body | none
    let p ← ArraySequence.parse ts
    guard (ArraySequence.verify (kind == "arraySequenceConstructor") p)
    return kind
  | ["arrayThis"] | ["arrayThisSloppy"] => do
    guard (headerOK header)
    let .ok ts := ArrayThis.lexAll body | none
    let p ← ArrayThis.parse ts
    guard (ArrayThis.verify (if kind == "arrayThis" then none else some false) p)
    return kind
  | ["arrayPrepare"] => do
    guard (headerOK header)
    let .ok ts := ArrayPrepare.lexAll body | none
    let p ← ArrayPrepare.parse ts
    guard (ArrayPrepare.verify false p)
    return kind
  | ["arrayEffects"] => do
    guard (headerOK header)
    let .ok ts := ArrayEffects.lexAll body | none
    let p ← ArrayEffects.parse ts
    guard (ArrayEffects.verify false p)
    return kind
  | ["arrayInherited"] => do
    guard (headerOK header)
    let .ok ts := ArrayInherited.lexAll body | none
    let p ← ArrayInherited.parse ts
    guard (ArrayInherited.verify false p)
    return kind
  | ["arrayZero"] => do
    guard (headerOK header)
    let .ok ts := ArrayZero.lexAll body | none
    let p ← ArrayZero.parse ts
    guard (ArrayZero.verify false p)
    return kind
  | ["arraySparse"] => do
    guard (headerOK header)
    let .ok ts := ArraySparse.lexAll body | none
    let p ← ArraySparse.parse ts
    guard (ArraySparse.verify false p)
    return kind
  | ["arrayOrder"] => do
    guard (headerOK header)
    let .ok ts := ArrayOrder.lexAll body | none
    let p ← ArrayOrder.parse ts
    guard (ArrayOrder.verify false p)
    return kind
  | ["arrayBarrierSloppy"] => do
    guard (headerOK header)
    let .ok ts := ArrayBarrier.lexAll body | none
    let p ← ArrayBarrier.parse ts
    guard (ArrayBarrier.verify (some false) p)
    return kind
  | ["arrayDelete"] => do
    guard (headerOK header)
    let .ok ts := ArrayDelete.lexAll body | none
    let p ← ArrayDelete.parse ts
    guard (ArrayDelete.verify false p)
    return kind
  | ["arrayHolder"] => do
    guard (headerOK header)
    let .ok ts := ArrayHolder.lexAll body | none
    let p ← ArrayHolder.parse ts
    guard (ArrayHolder.verify false p)
    return kind
  | ["arrayFormals"] => do
    guard (headerOK header)
    let .ok ts := ArrayFormals.lexAll body | none
    let p ← ArrayFormals.parse ts
    guard (ArrayFormals.verify false p)
    return kind
  | ["arrayCreated"] => do
    guard (headerOK header)
    let .ok ts := ArrayCreated.lexAll body | none
    let p ← ArrayCreated.parse ts
    guard (ArrayCreated.verify false p)
    return kind
  | ["resourceMetadata"] => do
    guard (headerOK header)
    let .ok ts := ResourceMetadata.lexAll body | none
    let p ← ResourceMetadata.parse ts
    guard (ResourceMetadata.check p)
    return kind
  | ["arrayLive"] => do
    guard (headerOK header)
    let .ok ts := ArrayLive.lexAll body | none
    let p ← ArrayLive.parse ts
    guard (ArrayLive.verify false p)
    return kind
  | ["editionMetadata"] => do
    guard (headerOK header)
    let .ok ts := EditionMetadata.lexAll body | none
    let p ← EditionMetadata.parse ts
    guard (EditionMetadata.check p)
    return kind
  | ["atomicsMetadata"] => do
    guard (headerOK header)
    let .ok ts := AtomicsMetadata.lexAll body | none
    let p ← AtomicsMetadata.parse ts
    guard (AtomicsMetadata.check p)
    return kind
  | ["arrayBrands"] => do
    guard (headerOK header)
    let .ok ts := ArrayBrands.lexAll body | none
    let p ← ArrayBrands.parse ts
    guard (ArrayBrands.verify false p)
    return kind
  | ["arrayEdge"] | ["arrayEdgeCompare"] => do
    guard (headerOK header)
    let .ok ts := ArrayEdge.lexAll body | none
    let p ← ArrayEdge.parse ts
    guard (ArrayEdge.verify (kind == "arrayEdgeCompare") p)
    return kind
  | ["arrayHost"] => do
    guard (headerOK header)
    let .ok ts := ArrayHost.lexAll body | none
    let p ← ArrayHost.parse ts
    guard (ArrayHost.verify false p)
    return kind
  | ["arrayNeedle"] => do
    guard (headerOK header)
    let .ok ts := ArrayNeedle.lexAll body | none
    let p ← ArrayNeedle.parse ts
    guard (ArrayNeedle.verify false p)
    return kind
  | ["arrayOffset"] => do
    guard (headerOK header)
    let .ok ts := ArrayOffset.lexAll body | none
    let p ← ArrayOffset.parse ts
    guard (ArrayOffset.verify false p)
    return kind
  | ["arrayProbesSloppy"] => do
    guard (headerOK header)
    let .ok ts := ArrayProbes.lexAll body | none
    let p ← ArrayProbes.parse ts
    guard (ArrayProbes.verify (some false) p)
    return kind
  | ["resourceStack"] => do
    guard (headerOK header)
    let .ok ts := ResourceStack.lexAll body | none
    let p ← ResourceStack.parse ts
    guard (ResourceStack.check p)
    return kind
  | ["resourceBrand"] => do
    guard (headerOK header)
    let .ok ts := ResourceBrand.lexAll body | none
    let p ← ResourceBrand.parse ts
    guard (ResourceBrand.check p)
    return kind
  | ["arrayHas"] => do
    guard (headerOK header)
    let .ok ts := ArrayHas.lexAll body | none
    let p ← ArrayHas.parse ts
    guard (ArrayHas.verify true p)
    return kind
  | ["resourceConstruct"] => do
    guard (headerOK header)
    let .ok ts := ResourceConstruct.lexAll body | none
    let p ← ResourceConstruct.parse ts
    guard (ResourceConstruct.check p)
    return kind
  | ["resourceIsConstructor"] => do
    guard (headerOK header)
    let .ok ts := ResourceIsConstructor.lexAll body | none
    let p ← ResourceIsConstructor.parse ts
    guard (ResourceIsConstructor.check p)
    return kind
  | ["resourceInspect"] => do
    guard (headerOK header)
    let .ok ts := ResourceInspect.lexAll body | none
    let p ← ResourceInspect.parse ts
    guard (ResourceInspect.check p)
    return kind
  | ["arrayIncludes"] | ["arrayIncludesCompare"] => do
    guard (headerOK header)
    let .ok ts := ArrayIncludes.lexAll body | none
    let p ← ArrayIncludes.parse ts
    guard (ArrayIncludes.verify (kind == "arrayIncludesCompare") p)
    return kind
  | ["resourceTurn"] => do
    guard (headerOK header)
    let .ok ts := ResourceTurn.lexAll body | none
    let p ← ResourceTurn.parse ts
    guard (ResourceTurn.check p)
    return kind
  | ["resourceReject"] => do
    guard (headerOK header)
    let .ok ts := ResourceReject.lexAll body | none
    let p ← ResourceReject.parse ts
    guard (ResourceReject.check p)
    return kind
  | ["arrayAt"] => do
    guard (headerOK header)
    let .ok ts := ArrayAt.lexAll body | none
    let p ← ArrayAt.parse ts
    guard (ArrayAt.verify p)
    return kind
  | ["resourceNewTarget"] => do
    guard (headerOK header)
    let .ok ts := ResourceNewTarget.lexAll body | none
    let p ← ResourceNewTarget.parse ts
    guard (ResourceNewTarget.check p)
    return kind
  | ["resourceTargetRealmCase"] => do
    guard (headerOK header)
    let .ok ts := ResourceTargetRealmCase.lexAll body | none
    let p ← ResourceTargetRealmCase.parse ts
    guard (ResourceTargetRealmCase.check p)
    return kind
  | ["arrayCopy"] | ["arrayCopyCompare"] => do
    guard (headerOK header)
    let .ok ts := ArrayCopy.lexAll body | none
    let p ← ArrayCopy.parse ts
    guard (ArrayCopy.verify (kind == "arrayCopyCompare") p)
    return kind
  | ["arrayCopyOrder"] => do
    guard (headerOK header)
    let .ok ts := ArrayCopyOrder.lexAll body | none
    let p ← ArrayCopyOrder.parse ts
    guard (ArrayCopyOrder.verify p)
    return kind
  | ["arrayBorrow"] | ["arrayBorrowCompare"] => do
    guard (headerOK header)
    let .ok ts := ArrayBorrow.lexAll body | none
    let p ← ArrayBorrow.parse ts
    guard (ArrayBorrow.verify (kind == "arrayBorrowCompare") p)
    return kind
  | ["arrayHook"] => do
    guard (headerOK header)
    let .ok ts := ArrayHook.lexAll body | none
    let p ← ArrayHook.parse ts
    guard (ArrayHook.verify p)
    return kind
  | ["resourceEffect"] => do
    guard (headerOK header)
    let .ok ts := ResourceEffect.lexAll body | none
    let p ← ResourceEffect.parse ts
    guard (ResourceEffect.check p)
    return kind
  | ["resourceEffectAsync"] => do
    guard (headerOK header)
    let .ok ts := ResourceEffectAsync.lexAll body | none
    let p ← ResourceEffectAsync.parse ts
    guard (ResourceEffectAsync.check p)
    return kind
  | ["resourceEffectMove"] => do
    guard (headerOK header)
    let .ok ts := ResourceEffectMove.lexAll body | none
    let p ← ResourceEffectMove.parse ts
    guard (ResourceEffectMove.check p)
    return kind
  | ["resourceEffectMoveAsync"] => do
    guard (headerOK header)
    let .ok ts := ResourceEffectMoveAsync.lexAll body | none
    let p ← ResourceEffectMoveAsync.parse ts
    guard (ResourceEffectMoveAsync.check p)
    return kind
  | ["resourceEffectOrder"] => do
    guard (headerOK header)
    let .ok ts := ResourceEffectOrder.lexAll body | none
    let p ← ResourceEffectOrder.parse ts
    guard (ResourceEffectOrder.check p)
    return kind
  | ["arrayRangeAbrupt"] => do
    guard (headerOK header)
    let .ok ts := ArrayRangeAbrupt.lexAll body | none
    let p ← ArrayRangeAbrupt.parse ts
    guard (ArrayRangeAbrupt.verify p)
    return kind
  | ["resourceSymbols"] => do
    guard (headerOK header)
    let .ok ts := ResourceSymbols.lexAll body | none
    let p ← ResourceSymbols.parse ts
    guard (ResourceSymbols.check p)
    return kind
  | ["resourceSymbolsRealm"] => do
    guard (headerOK header)
    let .ok ts := ResourceSymbolsRealm.lexAll body | none
    let p ← ResourceSymbolsRealm.parse ts
    guard (ResourceSymbolsRealm.check p)
    return kind
  | ["resourceSymbolsProperties"] => do
    guard (headerOK header)
    let .ok ts := ResourceSymbolsProperties.lexAll body | none
    let p ← ResourceSymbolsProperties.parse ts
    guard (ResourceSymbolsProperties.check p)
    return kind
  | ["arrayCut"] => do
    guard (headerOK header)
    let .ok ts := ArrayCut.lexAll body | none
    let p ← ArrayCut.parse ts
    guard (ArrayCut.verify p)
    return kind
  | ["arrayFlat"] => do
    guard (headerOK header)
    let .ok ts := ArrayFlat.lexAll body | none
    let p ← ArrayFlat.parse ts
    guard (ArrayFlat.verify .bare p)
    return kind
  | ["arrayFlatCompare"] => do
    guard (headerOK header)
    let .ok ts := ArrayFlat.lexAll body | none
    let p ← ArrayFlat.parse ts
    guard (ArrayFlat.verify .compare p)
    return kind
  | ["arrayFlatStrict"] => do
    guard (headerOK header)
    let .ok ts := ArrayFlat.lexAll body | none
    let p ← ArrayFlat.parse ts
    guard (ArrayFlat.verify .strict p)
    return kind
  | ["arrayFlatSpecies"] => do
    guard (headerOK header)
    let .ok ts := ArrayFlatSpecies.lexAll body | none
    let p ← ArrayFlatSpecies.parse ts
    guard (ArrayFlatSpecies.verify .bare p)
    return kind
  | ["arrayFlatSpeciesCompare"] => do
    guard (headerOK header)
    let .ok ts := ArrayFlatSpecies.lexAll body | none
    let p ← ArrayFlatSpecies.parse ts
    guard (ArrayFlatSpecies.verify .compare p)
    return kind
  | ["arrayFlatSpeciesProperties"] => do
    guard (headerOK header)
    let .ok ts := ArrayFlatSpecies.lexAll body | none
    let p ← ArrayFlatSpecies.parse ts
    guard (ArrayFlatSpecies.verify .properties p)
    return kind
  | ["suppression"] => do
    guard (headerOK header)
    let .ok ts := Suppression.lexAll body | none
    let p ← Suppression.parse ts
    guard (Suppression.check p)
    return kind
  | ["suppressionProperties"] => do
    guard (headerOK header)
    let .ok ts := SuppressionProperties.lexAll body | none
    let p ← SuppressionProperties.parse ts
    guard (SuppressionProperties.check p)
    return kind
  | ["suppressionConstructor"] => do
    guard (headerOK header)
    let .ok ts := SuppressionConstructor.lexAll body | none
    let p ← SuppressionConstructor.parse ts
    guard (SuppressionConstructor.check p)
    return kind
  | ["suppressionRealmCase"] => do
    guard (headerOK header)
    let .ok ts := SuppressionRealmCase.lexAll body | none
    let p ← SuppressionRealmCase.parse ts
    guard (SuppressionRealmCase.check p)
    return kind
  | ["arrayFlatProxy"] => do
    guard (headerOK header)
    let .ok ts := ArrayFlatProxy.lexAll body | none
    let p ← ArrayFlatProxy.parse ts
    guard (ArrayFlatProxy.verify p)
    return kind
  | ["arrayFlatLike"] | ["arrayFlatLikeCompare"] => do
    guard (headerOK header)
    let .ok ts := ArrayFlatLike.lexAll body | none
    let p ← ArrayFlatLike.parse ts
    guard (ArrayFlatLike.verify (kind == "arrayFlatLikeCompare") p)
    return kind
  | ["arrayFlatTyped"] => do
    guard (headerOK header)
    let .ok ts := ArrayFlatTyped.lexAll body | none
    let p ← ArrayFlatTyped.parse ts
    guard (ArrayFlatTyped.verify p)
    return kind
  | ["arrayAlphabet"] => do
    guard (headerOK header)
    let .ok ts := ArrayAlphabet.lexAll body | none
    let p ← ArrayAlphabet.parse ts
    guard (ArrayAlphabet.verify p)
    return kind
  | ["arrayRatings"] => do
    guard (headerOK header)
    guard (ArrayRatings.candidate body)
    return kind
  | ["arraySortInvalid"] => do
    guard (headerOK header)
    let .ok ts := ArraySortInvalid.lexAll body | none
    let p ← ArraySortInvalid.parse ts
    guard (ArraySortInvalid.verify p)
    return kind
  | ["arraySortHooks"] => do
    guard (headerOK header)
    let .ok ts := ArraySortHooks.lexAll body | none
    let p ← ArraySortHooks.parse ts
    guard (ArraySortHooks.verify p)
    return kind
  | ["arrayConcatItems"] => do
    guard (headerOK header)
    let .ok ts := ArrayConcatItems.lexAll body | none
    let p ← ArrayConcatItems.parse ts
    guard (ArrayConcatItems.verify .direct p)
    return kind
  | ["arrayConcatItemsCompare"] => do
    guard (headerOK header)
    let .ok ts := ArrayConcatItems.lexAll body | none
    let p ← ArrayConcatItems.parse ts
    guard (ArrayConcatItems.verify .compare p)
    return kind
  | ["arrayConcatItemsSloppy"] => do
    guard (headerOK header)
    let .ok ts := ArrayConcatItems.lexAll body | none
    let p ← ArrayConcatItems.parse ts
    guard (ArrayConcatItems.verify .sloppy p)
    return kind
  | ["arrayConcatProxy"] => do
    guard (headerOK header)
    let .ok ts := ArrayConcatProxy.lexAll body | none
    let p ← ArrayConcatProxy.parse ts
    guard (ArrayConcatProxy.verify p)
    return kind
  | ["arrayConcatCreate"] | ["arrayConcatCreateProperty"] => do
    guard (headerOK header)
    let .ok ts := ArrayConcatCreate.lexAll body | none
    let p ← ArrayConcatCreate.parse ts
    guard (ArrayConcatCreate.verify (kind == "arrayConcatCreateProperty") p)
    return kind
  | ["arrayConcatClass"] => do
    guard (headerOK header)
    let .ok ts := ArrayConcatClass.lexAll body | none
    let p ← ArrayConcatClass.parse ts
    guard (ArrayConcatClass.verify p)
    return kind
  | ["arrayConcatAccess"] => do
    guard (headerOK header)
    let .ok ts := ArrayConcatAccess.lexAll body | none
    let p ← ArrayConcatAccess.parse ts
    guard (ArrayConcatAccess.verify p)
    return kind
  | ["arrayConcatProto"] => do
    guard (headerOK header)
    let .ok ts := ArrayConcatProto.lexAll body | none
    let p ← ArrayConcatProto.parse ts
    guard (ArrayConcatProto.verify p)
    return kind
  | ["arrayConcatSparse"] => do
    guard (headerOK header)
    let .ok ts := ArrayConcatSparse.lexAll body | none
    let p ← ArrayConcatSparse.parse ts
    guard (ArrayConcatSparse.verify p)
    return kind
  | ["methodConstructors"] => do
    guard (headerOK header)
    let .ok ts := MethodConstructors.lexAll body | none
    let p ← MethodConstructors.parse ts
    guard (MethodConstructors.check p)
    return kind
  | ["methodBuiltin"] | ["methodBuiltin26"] => do
    guard (headerOK header)
    let .ok ts := MethodBuiltin.lexAll body | none
    let p ← MethodBuiltin.parse ts
    guard (MethodBuiltin.verify (kind == "methodBuiltin26") p)
    return kind
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
