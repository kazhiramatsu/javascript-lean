import Test262TypedFromEdit
import Test262TypedOfEdit
import Test262TypedFromTruncate
import Test262TypedCtorObject
import Test262TypedCtorPop
import Test262TypedRABSpan
import Test262TypedRABOffset
import Test262TypedRABSlice
import Test262TypedRABSpecies
import Test262TypedSliceAlias
import Test262TypedSortGate
import Test262TypedChangeInvalid
import Test262TypedSetOffset
import Test262TypedFillCoerce
import Test262TypedSetCoerce
import Test262TypedSetResize
import Test262TypedSetCastResize
import Test262TypedSetRetry
import Test262BufferBrand
import Test262BufferSurface
import Test262BufferProtect
import Test262TypedImmutableDataView
import Test262BufferCopy
import Test262BufferWindow
import Test262Uint8Immutable
import Test262BufferConversions
import Test262TypedImmutableGate
import Test262TypedImmutableSpecies
import Test262TypedImmutableCreate
import Test262TypedImmutableDescriptor
import Test262TypedImmutableDefine
import Test262TypedChangePreserves
import Test262TypedImmutableAtomic
import Test262TypedSetSameResize
import Test262TypedSliceCast
import Test262TypedNaNCopy
import Test262TypedNaNOrigin
import Test262TypedNaNCompare
import Test262TypedRABMapSpecies
import Test262TypedRABCopy
import Test262TypedRABFill
import Test262TypedRABFillOne
import Test262TypedRABBound
import Test262TypedRABZero
import Test262TypedSubDetach
import Test262TypedCtorBacked
import Test262TypedCtorSubclass
import Test262TypedCopyOffset
import Test262TypedRABOriginStage
import Test262TypedRABSetSourceStage
import Test262TypedRABSetTargetStage
import Test262TypedMixedSetStage
import Test262TypedSortResizeStage
import Test262TypedSortStable
import Test262ArraySortResizeStage
import Test262TypedRABBatchStage
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def typedFromEditCandidate (body : String) : Bool :=
  match TypedFromEdit.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedFromEdit.parse ts with
    | some p => TypedFromEdit.verify p
    | none => false

private def typedOfEditCandidate (body : String) : Bool :=
  match TypedOfEdit.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedOfEdit.parse ts with
    | some p => TypedOfEdit.verify p
    | none => false

private def typedFromTruncateCandidate (body : String) : Bool :=
  match TypedFromTruncate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedFromTruncate.parse ts with
    | some p => TypedFromTruncate.verify p
    | none => false

private def typedCtorObjectCandidate (body : String) : Bool :=
  match TypedCtorObject.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorObject.parse ts with
    | some p => TypedCtorObject.verify p
    | none => false

private def typedCtorPopCandidate (body : String) : Bool :=
  match TypedCtorPop.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorPop.parse ts with
    | some p => TypedCtorPop.verify p
    | none => false

private def typedRABSpanCandidate (body : String) : Bool :=
  match TypedRABSpan.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABSpan.parse ts with
    | some p => TypedRABSpan.verify p
    | none => false

private def typedRABOffsetCandidate (body : String) : Bool :=
  match TypedRABOffset.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABOffset.parse ts with
    | some p => TypedRABOffset.verify p
    | none => false

private def typedRABSliceCandidate (body : String) : Bool :=
  match TypedRABSlice.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABSlice.parse ts with
    | some p => TypedRABSlice.verify p
    | none => false

private def typedRABSpeciesCandidate (body : String) : Bool :=
  match TypedRABSpecies.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABSpecies.parse ts with
    | some p => TypedRABSpecies.verify p
    | none => false

private def typedSliceAliasCandidate (body : String) : Bool :=
  match TypedSliceAlias.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSliceAlias.parse ts with
    | some p => TypedSliceAlias.verify p
    | none => false

private def typedSortGateCandidate (body : String) : Bool :=
  match TypedSortGate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSortGate.parse ts with
    | some p => TypedSortGate.verify p
    | none => false

private def typedChangeInvalidCandidate (body : String) : Bool :=
  match TypedChangeInvalid.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedChangeInvalid.parse ts with
    | some p => TypedChangeInvalid.verify true p
    | none => false

private def typedChangeBorrowCandidate (body : String) : Bool :=
  match TypedChangeInvalid.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedChangeInvalid.parse ts with
    | some p => TypedChangeInvalid.verify false p
    | none => false

private def typedSetOffsetCandidate (body : String) : Bool :=
  match TypedSetOffset.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetOffset.parse ts with
    | some p => TypedSetOffset.verify p
    | none => false

private def typedFillCoerceCandidate (body : String) : Bool :=
  match TypedFillCoerce.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedFillCoerce.parse ts with
    | some p => TypedFillCoerce.verify p
    | none => false

private def typedSetCoerceCandidate (body : String) : Bool :=
  match TypedSetCoerce.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetCoerce.parse ts with
    | some p => TypedSetCoerce.verify p
    | none => false

private def typedSetResizeCandidate (body : String) : Bool :=
  match TypedSetResize.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetResize.parse ts with
    | some p => TypedSetResize.verify p
    | none => false

private def typedSetCastResizeCandidate (body : String) : Bool :=
  match TypedSetCastResize.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetCastResize.parse ts with
    | some p => TypedSetCastResize.verify p
    | none => false

private def typedSetRetryCandidate (body : String) : Bool :=
  match TypedSetRetry.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetRetry.parse ts with
    | some p => TypedSetRetry.verify p
    | none => false

private def typedImmutableGateCandidate (body : String) : Bool :=
  match TypedImmutableGate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedImmutableGate.parse ts with
    | some p => TypedImmutableGate.verify p
    | none => false

private def typedImmutableSpeciesCandidate (body : String) : Bool :=
  match TypedImmutableSpecies.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedImmutableSpecies.parse ts with
    | some p => TypedImmutableSpecies.verify p
    | none => false

private def typedImmutableCreateCandidate (body : String) : Bool :=
  match TypedImmutableCreate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedImmutableCreate.parse ts with
    | some p => TypedImmutableCreate.verify p
    | none => false

private def typedImmutableDescriptorCandidate (body : String) : Bool :=
  match TypedImmutableDescriptor.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedImmutableDescriptor.parse ts with
    | some p => TypedImmutableDescriptor.verify p
    | none => false

private def typedImmutableDefineCandidate (body : String) : Bool :=
  match TypedImmutableDefine.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedImmutableDefine.parse ts with
    | some p => TypedImmutableDefine.verify p
    | none => false

private def typedChangePreservesCandidate (body : String) : Bool :=
  match TypedChangePreserves.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedChangePreserves.parse ts with
    | some p => TypedChangePreserves.verify p
    | none => false

private def typedImmutableAtomicCandidate (body : String) : Bool :=
  match TypedImmutableAtomic.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedImmutableAtomic.parse ts with
    | some p => TypedImmutableAtomic.verify p
    | none => false

private def typedSetSameResizeCandidate (body : String) : Bool :=
  match TypedSetSameResize.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetSameResize.parse ts with
    | some p => TypedSetSameResize.verify false p
    | none => false

private def typedSliceCastCandidate (body : String) : Bool :=
  match TypedSliceCast.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSliceCast.parse ts with
    | some p => TypedSliceCast.verify p
    | none => false

private def typedNaNCopyCandidate (body : String) : Bool :=
  match TypedNaNCopy.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedNaNCopy.parse ts with
    | some p => TypedNaNCopy.verify p
    | none => false

private def typedNaNOriginCandidate (body : String) : Bool :=
  match TypedNaNOrigin.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedNaNOrigin.parse ts with
    | some p => TypedNaNOrigin.verify p
    | none => false

private def typedNaNCompareCandidate (body : String) : Bool :=
  match TypedNaNCompare.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedNaNCompare.parse ts with
    | some p => TypedNaNCompare.verify p
    | none => false

private def typedRABMapSpeciesCandidate (body : String) : Bool :=
  match TypedRABMapSpecies.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABMapSpecies.parse ts with
    | some p => TypedRABMapSpecies.verify p
    | none => false

private def typedRABCopyCandidate (body : String) : Bool :=
  match TypedRABCopy.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABCopy.parse ts with
    | some p => TypedRABCopy.verify p
    | none => false

private def typedRABFillCandidate (body : String) : Bool :=
  match TypedRABFill.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABFill.parse ts with
    | some p => TypedRABFill.verify p
    | none => false

private def typedRABFillOneCandidate (body : String) : Bool :=
  match TypedRABFillOne.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABFillOne.parse ts with
    | some p => TypedRABFillOne.verify p
    | none => false

private def typedRABBoundCandidate (body : String) : Bool :=
  match TypedRABBound.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABBound.parse ts with
    | some p => TypedRABBound.verify p
    | none => false

private def typedRABZeroCandidate (body : String) : Bool :=
  match TypedRABZero.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRABZero.parse ts with
    | some p => TypedRABZero.verify p
    | none => false

private def typedSubDetachCandidate (body : String) : Bool :=
  match TypedSubDetach.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSubDetach.parse ts with
    | some p => TypedSubDetach.verify p
    | none => false

private def typedCtorBackedCandidate (body : String) : Bool :=
  match TypedCtorBacked.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorBacked.parse ts with
    | some p => TypedCtorBacked.verify p
    | none => false

private def typedCtorSubclassCandidate (body : String) : Bool :=
  match TypedCtorSubclass.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorSubclass.parse ts with
    | some p => TypedCtorSubclass.verify p
    | none => false

private def typedCopyOffsetCandidate (body : String) : Bool :=
  match TypedCopyOffset.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCopyOffset.parse ts with
    | some p => TypedCopyOffset.verify p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["typedFromDetach"] => do
    guard (headerOK header)
    guard (typedFromEditCandidate body)
    return kind
  | ["typedFromShrink"] => do
    guard (headerOK header)
    guard (typedFromEditCandidate body)
    return kind
  | ["typedOfEdit"] => do
    guard (headerOK header)
    guard (typedOfEditCandidate body)
    return kind
  | ["typedFromTruncate"] => do
    guard (headerOK header)
    guard (typedFromTruncateCandidate body)
    return kind
  | ["typedCtorObject"] => do
    guard (headerOK header)
    guard (typedCtorObjectCandidate body)
    return kind
  | ["typedCtorPop"] => do
    guard (headerOK header)
    guard (typedCtorPopCandidate body)
    return kind
  | ["typedRABSpan"] => do
    guard (headerOK header)
    guard (typedRABSpanCandidate body)
    return kind
  | ["typedRABOffset"] => do
    guard (headerOK header)
    guard (typedRABOffsetCandidate body)
    return kind
  | ["typedRABSlice"] => do
    guard (headerOK header)
    guard (typedRABSliceCandidate body)
    return kind
  | ["typedRABSpecies"] => do
    guard (headerOK header)
    guard (typedRABSpeciesCandidate body)
    return kind
  | ["typedSliceAlias"] => do
    guard (headerOK header)
    guard (typedSliceAliasCandidate body)
    return kind
  | ["typedSortGate"] => do
    guard (headerOK header)
    guard (typedSortGateCandidate body)
    return kind
  | ["typedChangeInvalid"] => do
    guard (headerOK header)
    guard (typedChangeInvalidCandidate body)
    return kind
  | ["typedChangeBorrow"] => do
    guard (headerOK header)
    guard (typedChangeBorrowCandidate body)
    return kind
  | ["typedSetOffset"] => do
    guard (headerOK header)
    guard (typedSetOffsetCandidate body)
    return kind
  | ["typedFillCoerce"] => do
    guard (headerOK header)
    guard (typedFillCoerceCandidate body)
    return kind
  | ["typedSetCoerce"] => do
    guard (headerOK header)
    guard (typedSetCoerceCandidate body)
    return kind
  | ["typedSetResize"] => do
    guard (headerOK header)
    guard (typedSetResizeCandidate body)
    return kind
  | ["typedSetCastResize"] => do
    guard (headerOK header)
    guard (typedSetCastResizeCandidate body)
    return kind
  | ["typedSetRetry"] => do
    guard (headerOK header)
    guard (typedSetRetryCandidate body)
    return kind
  | ["typedImmutableBufferBrand"] | ["typedImmutableBufferMethod"] => do
    guard (headerOK header)
    let .ok ts := BufferBrand.lex body | none
    let p ← BufferBrand.parse ts
    guard (BufferBrand.approved (kind == "typedImmutableBufferMethod") p)
    return kind
  | ["typedImmutableBufferSurface"] | ["typedImmutableBufferConstructor"] => do
    guard (headerOK header)
    let .ok ts := BufferSurface.lex body | none
    let p ← BufferSurface.parse ts
    guard (BufferSurface.approved (kind == "typedImmutableBufferConstructor") p)
    return kind
  | ["typedImmutableBufferProtect"] | ["typedImmutableBufferDetach"] | ["typedImmutableBufferReentry"] => do
    guard (headerOK header)
    let .ok ts := BufferProtect.lex body | none
    let p ← BufferProtect.parse ts
    guard (BufferProtect.approved (if kind == "typedImmutableBufferDetach" then .detached else if kind == "typedImmutableBufferReentry" then .reentry else .protect) p)
    return kind
  | ["typedImmutableDataView"] => do
    guard (headerOK header)
    let .ok ts := TypedImmutableDataView.lex body | none
    let p ← TypedImmutableDataView.parse ts
    guard (TypedImmutableDataView.approved p)
    return kind
  | ["typedImmutableBufferCopy"] => do
    guard (headerOK header)
    let .ok ts := BufferCopy.lex body | none
    let p ← BufferCopy.parse ts
    guard (BufferCopy.check p)
    return kind
  | ["typedImmutableBufferSlice"] | ["typedImmutableBufferSliceDetach"] => do
    guard (headerOK header)
    let .ok ts := BufferWindow.lex body | none
    let p ← BufferWindow.parse ts
    guard (BufferWindow.approved (kind == "typedImmutableBufferSliceDetach") p)
    return kind
  | ["typedImmutableUint8"] => do
    guard (headerOK header)
    let .ok ts := Uint8Immutable.lex body | none
    let p ← Uint8Immutable.parse ts
    guard (Uint8Immutable.approved p)
    return kind
  | ["typedImmutableBufferConversions"] => do
    guard (headerOK header)
    guard (BufferConversions.accepted body)
    return kind
  | ["typedImmutableGate"] => do
    guard (headerOK header)
    guard (typedImmutableGateCandidate body)
    return kind
  | ["typedImmutableSpecies"] => do
    guard (headerOK header)
    guard (typedImmutableSpeciesCandidate body)
    return kind
  | ["typedImmutableCreate"] => do
    guard (headerOK header)
    guard (typedImmutableCreateCandidate body)
    return kind
  | ["typedImmutableDescriptor"] => do
    guard (headerOK header)
    guard (typedImmutableDescriptorCandidate body)
    return kind
  | ["typedImmutableDefine"] => do
    guard (headerOK header)
    guard (typedImmutableDefineCandidate body)
    return kind
  | ["typedChangePreserves"] => do
    guard (headerOK header)
    guard (typedChangePreservesCandidate body)
    return kind
  | ["typedImmutableAtomic"] => do
    guard (headerOK header)
    guard (typedImmutableAtomicCandidate body)
    return kind
  | ["typedSetSameResize"] => do
    guard (headerOK header)
    guard (typedSetSameResizeCandidate body)
    return kind
  | ["typedSliceCast"] => do
    guard (headerOK header)
    guard (typedSliceCastCandidate body)
    return kind
  | ["typedNaNCopy"] => do
    guard (headerOK header)
    guard (typedNaNCopyCandidate body)
    return kind
  | ["typedNaNOrigin"] => do
    guard (headerOK header)
    guard (typedNaNOriginCandidate body)
    return kind
  | ["typedNaNCompare"] => do
    guard (headerOK header)
    guard (typedNaNCompareCandidate body)
    return kind
  | ["typedRABMapSpecies"] => do
    guard (headerOK header)
    guard (typedRABMapSpeciesCandidate body)
    return kind
  | ["typedRABCopy"] => do
    guard (headerOK header)
    guard (typedRABCopyCandidate body)
    return kind
  | ["typedRABFill"] => do
    guard (headerOK header)
    guard (typedRABFillCandidate body)
    return kind
  | ["typedRABFillOne"] => do
    guard (headerOK header)
    guard (typedRABFillOneCandidate body)
    return kind
  | ["typedRABBound"] => do
    guard (headerOK header)
    guard (typedRABBoundCandidate body)
    return kind
  | ["typedRABZero"] => do
    guard (headerOK header)
    guard (typedRABZeroCandidate body)
    return kind
  | ["typedSubDetach"] => do
    guard (headerOK header)
    guard (typedSubDetachCandidate body)
    return kind
  | ["typedCtorBacked"] => do
    guard (headerOK header)
    guard (typedCtorBackedCandidate body)
    return kind
  | ["typedCtorSubclass"] => do
    guard (headerOK header)
    guard (typedCtorSubclassCandidate body)
    return kind
  | ["typedCopyOffset"] => do
    guard (headerOK header)
    guard (typedCopyOffsetCandidate body)
    return kind
  | ["typedRABOrigin"] => do
    guard (headerOK header)
    let .ok ts := TypedRABOrigin.lexAll body | none
    let xs ← TypedRABOrigin.parse ts
    guard (TypedRABOrigin.verify xs)
    return kind
  | ["typedRABSetSource"] => do
    guard (headerOK header)
    let .ok ts := TypedRABSetSource.lexAll body | none
    let xs ← TypedRABSetSource.parse ts
    guard (TypedRABSetSource.verify xs)
    return kind
  | ["typedRABSetTarget"] => do
    guard (headerOK header)
    let .ok ts := TypedRABSetTarget.lexAll body | none
    let xs ← TypedRABSetTarget.parse ts
    guard (TypedRABSetTarget.verify xs)
    return kind
  | ["typedMixedSet"] => do
    guard (headerOK header)
    let .ok ts := TypedMixedSet.lexAll body | none
    let xs ← TypedMixedSet.parse ts
    guard (TypedMixedSet.verify xs)
    return kind
  | ["typedSortResize"] => do
    guard (headerOK header)
    let .ok ts := TypedSortResize.lexAll body | none
    let xs ← TypedSortResize.parse ts
    guard (TypedSortResize.verify xs)
    return kind
  | ["typedSortStable"] => do
    guard (headerOK header)
    let .ok ts := TypedSortStable.lexAll body | none
    let xs ← TypedSortStable.parse ts
    guard (TypedSortStable.verify xs)
    return kind
  | ["arraySortResize"] => do
    guard (headerOK header)
    let .ok ts := ArraySortResize.lexAll body | none
    let xs ← ArraySortResize.parse ts
    guard (ArraySortResize.verify xs)
    return kind
  | ["typedRABBatch"] => do
    guard (headerOK header)
    let .ok ts := TypedRABBatch.lexAll body | none
    let xs ← TypedRABBatch.parse ts
    guard (TypedRABBatch.verify xs)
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
