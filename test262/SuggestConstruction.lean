import Test262TypedCtorProto
import Test262TypedCtorRealm
import Test262TypedCtorNew
import Test262TypedCtorCopy
import Test262TypedCtorBuffer
import Test262TypedCtorDetach
import Test262TypedCtorIndex
import Test262TypedSearch
import Test262TypedSearchDetach
import Test262TypedSearchNaN
import Test262TypedStaticGate
import Test262TypedStaticValues
import Test262TypedStaticMap
import Test262TypedStaticCustom
import Test262TypedStaticAbrupt
import Test262TypedSetGate
import Test262TypedSetDetach
import Test262TypedSetEffects
import Test262TypedSetLate
import Test262TypedSetPayload
import Test262TypedSetTables
import Test262TypedSetSlots
import Test262TypedSetPrimitive
import Test262TypedSetBigInt
import Test262TypedSetWidth
import Test262TypedSetContent
import Test262TypedRange
import Test262TypedRangeGate
import Test262TypedRangeFill
import Test262TypedRangeDetach
import Test262TypedRangeReturn
import Test262TypedWindow
import Test262TypedWindowGate
import Test262TypedWindowSizes
import Test262TypedJoin
import Test262TypedWindowDiff
import Test262TypedInternal
import Test262TypedJoinDetach
import Test262ArrayLocaleElementsArgs
import Test262ArrayCoercionStage
import Test262ArraySignedStage
import Test262ArrayBoundaryProgram
import Test262ArrayIntrinsicStage
import Test262ArrayShorten
import Test262ArrayBareStage
import Test262ArraySpliceWrites
import Test262ArraySortPair
import Test262ArrayJoinGrowth
import Test262TypedJoinGrowth
import Test262TypedJoinOnce
import Test262TypedInput
import Test262TypedInputCells
import Test262TypedInputHooks
import Test262TypedInputBig
import Test262TypedInputWidth
import Test262TypedLocale
import Test262TypedLocaleFormat
import Test262TypedLocaleTag
import Test262TypedLocaleCapture
import Test262TypedIterCore
import Test262TypedIterPair
import Test262TypedGetter
import Test262TypedOwnKeys
import Test262TypedOwnResize
import Test262TypedHas
import Test262TypedOwnDetach
import Test262TypedOwnInfinity
import Test262TypedDefine
import Test262TypedRelative
import Test262TypedWith
import Test262TypedWithEdit
import Test262TypedWithResize
import Test262TypedChange
import Test262TypedChangeKind
import Test262TypedChangeLength
import Test262TypedSort
import Test262TypedAnswer
import Test262TypedAnswerAny
import Test262TypedAnswerBool
import Test262TypedTransform
import Test262TypedFilterOrder
import Test262TypedFilterCut
import Test262TypedReverse
import Test262TypedInPlaceLength
import Test262TypedInPlaceSurface
import Test262TypedOtherSet
import Test262TypedSliceDetach
import Test262TypedWindowAlias
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def typedCtorProtoCandidate (body : String) : Bool :=
  match TypedCtorProto.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorProto.parse ts with
    | some p => TypedCtorProto.verify p
    | none => false

private def typedCtorRealmCandidate (body : String) : Bool :=
  match TypedCtorRealm.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorRealm.parse ts with
    | some p => TypedCtorRealm.verify p
    | none => false

private def typedCtorNewCandidate (body : String) : Bool :=
  match TypedCtorNew.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorNew.parse ts with
    | some p => TypedCtorNew.verify p
    | none => false

private def typedCtorBufferCandidate (body : String) : Bool :=
  match TypedCtorBuffer.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorBuffer.parse ts with
    | some p => TypedCtorBuffer.verify p
    | none => false

private def typedCtorDetachCandidate (body : String) : Bool :=
  match TypedCtorDetach.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorDetach.parse ts with
    | some p => TypedCtorDetach.verify p
    | none => false

private def typedCtorIndexCandidate (body : String) : Bool :=
  match TypedCtorIndex.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorIndex.parse ts with
    | some p => TypedCtorIndex.verify p
    | none => false

private def typedSearchCandidate (body : String) : Bool :=
  match TypedSearch.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSearch.parse ts with
    | some p => TypedSearch.verify p
    | none => false

private def typedSearchDetachCandidate (body : String) : Bool :=
  match TypedSearchDetach.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSearchDetach.parse ts with
    | some p => TypedSearchDetach.verify p
    | none => false

private def typedSearchNaNCandidate (body : String) : Bool :=
  match TypedSearchNaN.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSearchNaN.parse ts with
    | some p => TypedSearchNaN.verify p
    | none => false

private def typedStaticGateCandidate (body : String) : Bool :=
  match TypedStaticGate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedStaticGate.parse ts with
    | some p => TypedStaticGate.verify p
    | none => false

private def typedStaticValuesCandidate (body : String) : Bool :=
  match TypedStaticValues.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedStaticValues.parse ts with
    | some p => TypedStaticValues.verify p
    | none => false

private def typedStaticMapCandidate (body : String) : Bool :=
  match TypedStaticMap.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedStaticMap.parse ts with
    | some p => TypedStaticMap.verify p
    | none => false

private def typedStaticMapSloppyCandidate (body : String) : Bool :=
  match TypedStaticMap.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedStaticMap.parse ts with
    | some p => TypedStaticMap.verifyMode false p
    | none => false

private def typedStaticMapStrictCandidate (body : String) : Bool :=
  match TypedStaticMap.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedStaticMap.parse ts with
    | some p => TypedStaticMap.verifyMode true p
    | none => false

private def typedStaticCustomCandidate (body : String) : Bool :=
  match TypedStaticCustom.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedStaticCustom.parse ts with
    | some p => TypedStaticCustom.verify p
    | none => false

private def typedStaticAbruptCandidate (body : String) : Bool :=
  match TypedStaticAbrupt.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedStaticAbrupt.parse ts with
    | some p => TypedStaticAbrupt.verify p
    | none => false

private def typedSetGateCandidate (body : String) : Bool :=
  match TypedSetGate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetGate.parse ts with
    | some p => TypedSetGate.verify p
    | none => false

private def typedSetDetachCandidate (body : String) : Bool :=
  match TypedSetDetach.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetDetach.parse ts with
    | some p => TypedSetDetach.verify p
    | none => false

private def typedSetEffectsCandidate (body : String) : Bool :=
  match TypedSetEffects.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetEffects.parse ts with
    | some p => TypedSetEffects.verify p
    | none => false

private def typedSetLateCandidate (body : String) : Bool :=
  match TypedSetLate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetLate.parse ts with
    | some p => TypedSetLate.verify p
    | none => false

private def typedSetPayloadCandidate (body : String) : Bool :=
  match TypedSetPayload.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetPayload.parse ts with
    | some p => TypedSetPayload.verify p
    | none => false

private def typedSetTablesCandidate (body : String) : Bool :=
  match TypedSetTables.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetTables.parse ts with
    | some p => TypedSetTables.verify p
    | none => false

private def typedSetSlotsCandidate (body : String) : Bool :=
  match TypedSetSlots.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetSlots.parse ts with
    | some p => TypedSetSlots.verify p
    | none => false

private def typedSetPrimitiveCandidate (body : String) : Bool :=
  match TypedSetPrimitive.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetPrimitive.parse ts with
    | some p => TypedSetPrimitive.verify p
    | none => false

private def typedSetBigIntCandidate (body : String) : Bool :=
  match TypedSetBigInt.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetBigInt.parse ts with
    | some p => TypedSetBigInt.verify p
    | none => false

private def typedSetWidthCandidate (body : String) : Bool :=
  match TypedSetWidth.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetWidth.parse ts with
    | some p => TypedSetWidth.verify p
    | none => false

private def typedSetContentCandidate (body : String) : Bool :=
  match TypedSetContent.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSetContent.parse ts with
    | some p => TypedSetContent.verify p
    | none => false

private def typedRangeCandidate (body : String) : Bool :=
  match TypedRange.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRange.parse ts with
    | some p => TypedRange.verify p
    | none => false

private def typedRangeGateCandidate (body : String) : Bool :=
  match TypedRangeGate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRangeGate.parse ts with
    | some p => TypedRangeGate.verify p
    | none => false

private def typedRangeFillCandidate (body : String) : Bool :=
  match TypedRangeFill.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRangeFill.parse ts with
    | some p => TypedRangeFill.verify p
    | none => false

private def typedRangeDetachCandidate (body : String) : Bool :=
  match TypedRangeDetach.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRangeDetach.parse ts with
    | some p => TypedRangeDetach.verify p
    | none => false

private def typedRangeReturnCandidate (body : String) : Bool :=
  match TypedRangeReturn.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRangeReturn.parse ts with
    | some p => TypedRangeReturn.verify p
    | none => false

private def typedWindowCandidate (body : String) : Bool :=
  match TypedWindow.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWindow.parse ts with
    | some p => TypedWindow.verify p
    | none => false

private def typedWindowGateCandidate (body : String) : Bool :=
  match TypedWindowGate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWindowGate.parse ts with
    | some p => TypedWindowGate.verify p
    | none => false

private def typedWindowSizesCandidate (body : String) : Bool :=
  match TypedWindowSizes.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWindowSizes.parse ts with
    | some p => TypedWindowSizes.verify p
    | none => false

private def typedJoinCandidate (body : String) : Bool :=
  match TypedJoin.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedJoin.parse ts with
    | some p => TypedJoin.verify p
    | none => false

private def typedWindowDiffCandidate (body : String) : Bool :=
  match TypedWindowDiff.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWindowDiff.parse ts with
    | some p => TypedWindowDiff.verify p
    | none => false

private def typedInternalCandidate (body : String) : Bool :=
  match TypedInternal.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedInternal.parse ts with
    | some p => TypedInternal.verify p
    | none => false

private def typedJoinDetachCandidate (body : String) : Bool :=
  match TypedJoinDetach.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedJoinDetach.parse ts with
    | some p => TypedJoinDetach.verify p
    | none => false

private def typedJoinGrowthCandidate (body : String) : Bool :=
  match TypedJoinGrowth.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedJoinGrowth.parse ts with
    | some p => TypedJoinGrowth.verify p
    | none => false

private def typedJoinOnceCandidate (body : String) : Bool :=
  match TypedJoinOnce.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedJoinOnce.parse ts with
    | some p => TypedJoinOnce.verify p
    | none => false

private def typedInputCandidate (body : String) : Bool :=
  match TypedInput.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedInput.parse ts with
    | some p => TypedInput.verify p
    | none => false

private def typedInputCellsCandidate (body : String) : Bool :=
  match TypedInputCells.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedInputCells.parse ts with
    | some p => TypedInputCells.verify p
    | none => false

private def typedInputHooksCandidate (body : String) : Bool :=
  match TypedInputHooks.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedInputHooks.parse ts with
    | some p => TypedInputHooks.verify p
    | none => false

private def typedInputBigCandidate (body : String) : Bool :=
  match TypedInputBig.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedInputBig.parse ts with
    | some p => TypedInputBig.verify p
    | none => false

private def typedInputWidthCandidate (body : String) : Bool :=
  match TypedInputWidth.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedInputWidth.parse ts with
    | some p => TypedInputWidth.verify p
    | none => false

private def typedLocaleCandidate (body : String) : Bool :=
  match TypedLocale.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedLocale.parse ts with
    | some p => TypedLocale.verify p
    | none => false

private def typedLocaleFormatCandidate (body : String) : Bool :=
  match TypedLocaleFormat.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedLocaleFormat.parse ts with
    | some p => TypedLocaleFormat.verify p
    | none => false

private def typedLocaleTagCandidate (body : String) : Bool :=
  match TypedLocaleTag.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedLocaleTag.parse ts with
    | some p => TypedLocaleTag.verify p
    | none => false

private def typedLocaleCaptureCandidate (body : String) : Bool :=
  match TypedLocaleCapture.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedLocaleCapture.parse ts with
    | some p => TypedLocaleCapture.verify p
    | none => false

private def typedIterCoreCandidate (body : String) : Bool :=
  match TypedIterCore.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedIterCore.parse ts with
    | some p => TypedIterCore.verify p
    | none => false

private def typedIterPairCandidate (body : String) : Bool :=
  match TypedIterPair.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedIterPair.parse ts with
    | some p => TypedIterPair.verify p
    | none => false

private def typedGetterCandidate (body : String) : Bool :=
  match TypedGetter.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedGetter.parse ts with
    | some p => TypedGetter.verify p
    | none => false

private def typedOwnKeysCandidate (body : String) : Bool :=
  match TypedOwnKeys.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedOwnKeys.parse ts with
    | some p => TypedOwnKeys.verify p
    | none => false

private def typedOwnResizeCandidate (body : String) : Bool :=
  match TypedOwnResize.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedOwnResize.parse ts with
    | some p => TypedOwnResize.verify p
    | none => false

private def typedHasCandidate (body : String) : Bool :=
  match TypedHas.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedHas.parse ts with
    | some p => TypedHas.verify p
    | none => false

private def typedOwnDetachCandidate (body : String) : Bool :=
  match TypedOwnDetach.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedOwnDetach.parse ts with
    | some p => TypedOwnDetach.verify p
    | none => false

private def typedOwnInfinityCandidate (body : String) : Bool :=
  match TypedOwnInfinity.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedOwnInfinity.parse ts with
    | some p => TypedOwnInfinity.verify p
    | none => false

private def typedDefineOrdinaryCandidate (body : String) : Bool :=
  match TypedDefine.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedDefine.parse .ordinary ts with
    | some p => TypedDefine.verify .ordinary p
    | none => false

private def typedDefineNumericCandidate (body : String) : Bool :=
  match TypedDefine.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedDefine.parse .numeric ts with
    | some p => TypedDefine.verify .numeric p
    | none => false

private def typedDefineClosedCandidate (body : String) : Bool :=
  match TypedDefine.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedDefine.parse .closed ts with
    | some p => TypedDefine.verify .closed p
    | none => false

private def typedRelativeCandidate (body : String) : Bool :=
  match TypedRelative.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedRelative.parse ts with
    | some p => TypedRelative.verify p
    | none => false

private def typedWithValuesCandidate (body : String) : Bool :=
  match TypedWith.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWith.parse .values ts with
    | some p => TypedWith.verify .values p
    | none => false

private def typedWithCallsCandidate (body : String) : Bool :=
  match TypedWith.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWith.parse .calls ts with
    | some p => TypedWith.verify .calls p
    | none => false

private def typedWithEditCandidate (body : String) : Bool :=
  match TypedWithEdit.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWithEdit.parse ts with
    | some p => TypedWithEdit.verify p
    | none => false

private def typedWithResizeCandidate (body : String) : Bool :=
  match TypedWithResize.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWithResize.parse .resize ts with
    | some p => TypedWithResize.verify .resize p
    | none => false

private def typedWithExtendCandidate (body : String) : Bool :=
  match TypedWithResize.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWithResize.parse .extend ts with
    | some p => TypedWithResize.verify .extend p
    | none => false

private def typedWithShrinkCandidate (body : String) : Bool :=
  match TypedWithResize.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWithResize.parse .shrink ts with
    | some p => TypedWithResize.verify .shrink p
    | none => false

private def typedWithDraftShrinkCandidate (body : String) : Bool :=
  match TypedWithResize.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWithResize.parse .draft ts with
    | some p => TypedWithResize.verify .draft p
    | none => false

private def typedChangeCandidate (body : String) : Bool :=
  match TypedChange.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedChange.parse ts with
    | some p => TypedChange.verify p
    | none => false

private def typedChangeKindCandidate (body : String) : Bool :=
  match TypedChangeKind.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedChangeKind.parse ts with
    | some p => TypedChangeKind.verify p
    | none => false

private def typedChangeLengthCandidate (body : String) : Bool :=
  match TypedChangeLength.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedChangeLength.parse ts with
    | some p => TypedChangeLength.verify p
    | none => false

private def typedSortCandidate (body : String) : Bool :=
  match TypedSort.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSort.parse .identity ts with
    | some p => TypedSort.verify .identity p
    | none => false

private def typedSortExplicitCandidate (body : String) : Bool :=
  match TypedSort.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSort.parse .explicit ts with
    | some p => TypedSort.verify .explicit p
    | none => false

private def typedSortValuesCandidate (body : String) : Bool :=
  match TypedSort.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSort.parse .values ts with
    | some p => TypedSort.verify .values p
    | none => false

private def typedAnswerCandidate (body : String) : Bool :=
  match TypedAnswer.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedAnswer.parse ts with
    | some p => TypedAnswer.verify p
    | none => false

private def typedAnswerAnyCandidate (body : String) : Bool :=
  match TypedAnswerAny.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedAnswerAny.parse ts with
    | some p => TypedAnswerAny.verify p
    | none => false

private def typedAnswerBoolCandidate (body : String) : Bool :=
  match TypedAnswerBool.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedAnswerBool.parse ts with
    | some p => TypedAnswerBool.verify p
    | none => false

private def typedTransformCandidate (body : String) : Bool :=
  match TypedTransform.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedTransform.parse .plain ts with
    | some p => TypedTransform.verify .plain p
    | none => false

private def typedTransformCompareCandidate (body : String) : Bool :=
  match TypedTransform.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedTransform.parse .compare ts with
    | some p => TypedTransform.verify .compare p
    | none => false

private def typedFilterOrderCandidate (body : String) : Bool :=
  match TypedFilterOrder.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedFilterOrder.parse ts with
    | some p => TypedFilterOrder.verify p
    | none => false

private def typedFilterDetachCandidate (body : String) : Bool :=
  match TypedFilterCut.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedFilterCut.parse .detach ts with
    | some p => TypedFilterCut.verify .detach p
    | none => false

private def typedFilterDraftDetachCandidate (body : String) : Bool :=
  match TypedFilterCut.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedFilterCut.parse .draftDetach ts with
    | some p => TypedFilterCut.verify .draftDetach p
    | none => false

private def typedFilterDraftShrinkCandidate (body : String) : Bool :=
  match TypedFilterCut.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedFilterCut.parse .draftShrink ts with
    | some p => TypedFilterCut.verify .draftShrink p
    | none => false

private def typedReverseCandidate (body : String) : Bool :=
  match TypedReverse.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedReverse.parse .identity ts with
    | some p => TypedReverse.verify .identity p
    | none => false

private def typedReverseViewsCandidate (body : String) : Bool :=
  match TypedReverse.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedReverse.parse .views ts with
    | some p => TypedReverse.verify .views p
    | none => false

private def typedReverseLengthCandidate (body : String) : Bool :=
  match TypedInPlaceLength.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedInPlaceLength.parse .reverse ts with
    | some p => TypedInPlaceLength.verify .reverse p
    | none => false

private def typedSortLengthCandidate (body : String) : Bool :=
  match TypedInPlaceLength.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedInPlaceLength.parse .sort ts with
    | some p => TypedInPlaceLength.verify .sort p
    | none => false

private def typedReversePropsCandidate (body : String) : Bool :=
  match TypedInPlaceSurface.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedInPlaceSurface.parse .props ts with
    | some p => TypedInPlaceSurface.verify .props p
    | none => false

private def typedSortPrimitiveCandidate (body : String) : Bool :=
  match TypedInPlaceSurface.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedInPlaceSurface.parse .primitive ts with
    | some p => TypedInPlaceSurface.verify .primitive p
    | none => false

private def typedOtherSetCandidate (body : String) : Bool :=
  match TypedOtherSet.lexAll body with
  | none => false
  | some ts => (TypedOtherSet.parse ts).any TypedOtherSet.verify

private def typedSliceDetachCandidate (body : String) : Bool :=
  match TypedSliceDetach.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedSliceDetach.parse ts with
    | some p => TypedSliceDetach.verify p
    | none => false

private def typedWindowAliasCandidate (body : String) : Bool :=
  match TypedWindowAlias.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWindowAlias.parse .own ts with
    | some p => TypedWindowAlias.verify .own p
    | none => false

private def typedWindowAliasValuesCandidate (body : String) : Bool :=
  match TypedWindowAlias.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedWindowAlias.parse .values ts with
    | some p => TypedWindowAlias.verify .values p
    | none => false

private def typedCtorCopyCandidate (body : String) : Bool :=
  match TypedCtorCopy.lexAll body with
  | .error _ => false
  | .ok ts =>
    match TypedCtorCopy.parse ts with
    | some p => TypedCtorCopy.verify p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["typedCtorProto"] => do
    guard (headerOK header)
    guard (typedCtorProtoCandidate body)
    return kind
  | ["typedCtorRealm"] => do
    guard (headerOK header)
    guard (typedCtorRealmCandidate body)
    return kind
  | ["typedCtorCopy"] => do
    guard (headerOK header)
    guard (typedCtorCopyCandidate body)
    return kind
  | ["typedCtorNew"] => do
    guard (headerOK header)
    guard (typedCtorNewCandidate body)
    return kind
  | ["typedCtorBuffer"] => do
    guard (headerOK header)
    guard (typedCtorBufferCandidate body)
    return kind
  | ["typedCtorDetach"] => do
    guard (headerOK header)
    guard (typedCtorDetachCandidate body)
    return kind
  | ["typedCtorIndex"] => do
    guard (headerOK header)
    guard (typedCtorIndexCandidate body)
    return kind
  | ["typedSearch"] => do
    guard (headerOK header)
    guard (typedSearchCandidate body)
    return kind
  | ["typedSearchDetach"] => do
    guard (headerOK header)
    guard (typedSearchDetachCandidate body)
    return kind
  | ["typedSearchNaN"] => do
    guard (headerOK header)
    guard (typedSearchNaNCandidate body)
    return kind
  | ["typedStaticGate"] => do
    guard (headerOK header)
    guard (typedStaticGateCandidate body)
    return kind
  | ["typedStaticValues"] => do
    guard (headerOK header)
    guard (typedStaticValuesCandidate body)
    return kind
  | ["typedStaticMap"] => do
    guard (headerOK header)
    guard (typedStaticMapCandidate body)
    return kind
  | ["typedStaticMapSloppy"] => do
    guard (headerOK header)
    guard (typedStaticMapSloppyCandidate body)
    return kind
  | ["typedStaticMapStrict"] => do
    guard (headerOK header)
    guard (typedStaticMapStrictCandidate body)
    return kind
  | ["typedStaticCustom"] => do
    guard (headerOK header)
    guard (typedStaticCustomCandidate body)
    return kind
  | ["typedStaticAbrupt"] => do
    guard (headerOK header)
    guard (typedStaticAbruptCandidate body)
    return kind
  | ["typedSetGate"] => do
    guard (headerOK header)
    guard (typedSetGateCandidate body)
    return kind
  | ["typedSetDetach"] => do
    guard (headerOK header)
    guard (typedSetDetachCandidate body)
    return kind
  | ["typedSetEffects"] => do
    guard (headerOK header)
    guard (typedSetEffectsCandidate body)
    return kind
  | ["typedSetLate"] => do
    guard (headerOK header)
    guard (typedSetLateCandidate body)
    return kind
  | ["typedSetPayload"] => do
    guard (headerOK header)
    guard (typedSetPayloadCandidate body)
    return kind
  | ["typedSetTables"] => do
    guard (headerOK header)
    guard (typedSetTablesCandidate body)
    return kind
  | ["typedSetSlots"] => do
    guard (headerOK header)
    guard (typedSetSlotsCandidate body)
    return kind
  | ["typedSetPrimitive"] => do
    guard (headerOK header)
    guard (typedSetPrimitiveCandidate body)
    return kind
  | ["typedSetBigInt"] => do
    guard (headerOK header)
    guard (typedSetBigIntCandidate body)
    return kind
  | ["typedSetWidth"] => do
    guard (headerOK header)
    guard (typedSetWidthCandidate body)
    return kind
  | ["typedSetContent"] => do
    guard (headerOK header)
    guard (typedSetContentCandidate body)
    return kind
  | ["typedRange"] => do
    guard (headerOK header)
    guard (typedRangeCandidate body)
    return kind
  | ["typedRangeGate"] => do
    guard (headerOK header)
    guard (typedRangeGateCandidate body)
    return kind
  | ["typedRangeFill"] => do
    guard (headerOK header)
    guard (typedRangeFillCandidate body)
    return kind
  | ["typedRangeDetach"] => do
    guard (headerOK header)
    guard (typedRangeDetachCandidate body)
    return kind
  | ["typedRangeReturn"] => do
    guard (headerOK header)
    guard (typedRangeReturnCandidate body)
    return kind
  | ["typedWindow"] => do
    guard (headerOK header)
    guard (typedWindowCandidate body)
    return kind
  | ["typedWindowGate"] => do
    guard (headerOK header)
    guard (typedWindowGateCandidate body)
    return kind
  | ["typedWindowSizes"] => do
    guard (headerOK header)
    guard (typedWindowSizesCandidate body)
    return kind
  | ["typedJoin"] => do
    guard (headerOK header)
    guard (typedJoinCandidate body)
    return kind
  | ["typedWindowDiff"] => do
    guard (headerOK header)
    guard (typedWindowDiffCandidate body)
    return kind
  | ["typedInternal"] => do
    guard (headerOK header)
    guard (typedInternalCandidate body)
    return kind
  | ["typedJoinDetach"] => do
    guard (headerOK header)
    guard (typedJoinDetachCandidate body)
    return kind
  | ["arrayLocaleArgs"] => do
    guard (headerOK header)
    let .ok ts := ArrayLocaleElements.Args.lexAll body | none
    let xs ← ArrayLocaleElements.Args.parse ts
    guard (ArrayLocaleElements.Args.verify xs)
    return kind
  | ["arrayCoercion"] => do
    guard (headerOK header)
    let p ← ArrayCoercion.proposal body
    guard (ArrayCoercion.verify p)
    return kind
  | ["arraySigned"] => do
    guard (headerOK header)
    let p ← ArraySigned.proposal body
    guard (ArraySigned.verify p)
    return kind
  | ["arrayBoundary"] => do
    guard (headerOK header)
    let .ok ts := ArrayBoundary.lexAll body | none
    let xs ← ArrayBoundary.parse ts
    guard (ArrayBoundary.verify xs)
    return kind
  | ["arrayIntrinsic"] => do
    guard (headerOK header)
    let p ← ArrayIntrinsic.proposal body
    guard (ArrayIntrinsic.verify p)
    return kind
  | ["arrayShorten"] => do
    guard (headerOK header)
    let .ok ts := ArrayShorten.lexAll body | none
    let xs ← ArrayShorten.parse ts
    guard (ArrayShorten.verify xs)
    return kind
  | ["arrayBare"] => do
    guard (headerOK header)
    let p ← ArrayBare.proposal body
    guard (ArrayBare.verify p)
    return kind
  | ["arraySpliceWrites"] => do
    guard (headerOK header)
    let .ok ts := ArraySpliceWrites.lexAll body | none
    let xs ← ArraySpliceWrites.parse ts
    guard (ArraySpliceWrites.verify false xs)
    return kind
  | ["arraySpliceWritesLog"] => do
    guard (headerOK header)
    let .ok ts := ArraySpliceWrites.lexAll body | none
    let xs ← ArraySpliceWrites.parse ts
    guard (ArraySpliceWrites.verify true xs)
    return kind
  | ["arraySortPairSloppy"] => do
    guard (headerOK header)
    let .ok ts := ArraySortPair.lexAll body | none
    let xs ← ArraySortPair.parse ts
    guard (ArraySortPair.verify false xs)
    return kind
  | ["arrayJoinGrowth"] => do
    guard (headerOK header)
    let .ok ts := ArrayJoinGrowth.lexAll body | none
    let xs ← ArrayJoinGrowth.parse ts
    guard (ArrayJoinGrowth.verify xs)
    return kind
  | ["typedJoinGrowth"] => do
    guard (headerOK header)
    guard (typedJoinGrowthCandidate body)
    return kind
  | ["typedJoinOnce"] => do
    guard (headerOK header)
    guard (typedJoinOnceCandidate body)
    return kind
  | ["typedInput"] => do
    guard (headerOK header)
    guard (typedInputCandidate body)
    return kind
  | ["typedInputCells"] => do
    guard (headerOK header)
    guard (typedInputCellsCandidate body)
    return kind
  | ["typedInputHooks"] => do
    guard (headerOK header)
    guard (typedInputHooksCandidate body)
    return kind
  | ["typedInputBig"] => do
    guard (headerOK header)
    guard (typedInputBigCandidate body)
    return kind
  | ["typedInputWidth"] => do
    guard (headerOK header)
    guard (typedInputWidthCandidate body)
    return kind
  | ["typedLocale"] => do
    guard (headerOK header)
    guard (typedLocaleCandidate body)
    return kind
  | ["typedLocaleFormat"] => do
    guard (headerOK header)
    guard (typedLocaleFormatCandidate body)
    return kind
  | ["typedLocaleTag"] => do
    guard (headerOK header)
    guard (typedLocaleTagCandidate body)
    return kind
  | ["typedLocaleCapture"] => do
    guard (headerOK header)
    guard (typedLocaleCaptureCandidate body)
    return kind
  | ["typedIterCore"] => do
    guard (headerOK header)
    guard (typedIterCoreCandidate body)
    return kind
  | ["typedIterPair"] => do
    guard (headerOK header)
    guard (typedIterPairCandidate body)
    return kind
  | ["typedGetter"] => do
    guard (headerOK header)
    guard (typedGetterCandidate body)
    return kind
  | ["typedOwnKeys"] => do
    guard (headerOK header)
    guard (typedOwnKeysCandidate body)
    return kind
  | ["typedOwnResize"] => do
    guard (headerOK header)
    guard (typedOwnResizeCandidate body)
    return kind
  | ["typedHas"] => do
    guard (headerOK header)
    guard (typedHasCandidate body)
    return kind
  | ["typedOwnDetach"] => do
    guard (headerOK header)
    guard (typedOwnDetachCandidate body)
    return kind
  | ["typedOwnInfinity"] => do
    guard (headerOK header)
    guard (typedOwnInfinityCandidate body)
    return kind
  | ["typedDefineOrdinary"] => do
    guard (headerOK header)
    guard (typedDefineOrdinaryCandidate body)
    return kind
  | ["typedDefineNumeric"] => do
    guard (headerOK header)
    guard (typedDefineNumericCandidate body)
    return kind
  | ["typedDefineClosed"] => do
    guard (headerOK header)
    guard (typedDefineClosedCandidate body)
    return kind
  | ["typedRelative"] => do
    guard (headerOK header)
    guard (typedRelativeCandidate body)
    return kind
  | ["typedWithValues"] => do
    guard (headerOK header)
    guard (typedWithValuesCandidate body)
    return kind
  | ["typedWithCalls"] => do
    guard (headerOK header)
    guard (typedWithCallsCandidate body)
    return kind
  | ["typedWithEdit"] => do
    guard (headerOK header)
    guard (typedWithEditCandidate body)
    return kind
  | ["typedWithResize"] => do
    guard (headerOK header)
    guard (typedWithResizeCandidate body)
    return kind
  | ["typedWithExtend"] => do
    guard (headerOK header)
    guard (typedWithExtendCandidate body)
    return kind
  | ["typedWithShrink"] => do
    guard (headerOK header)
    guard (typedWithShrinkCandidate body)
    return kind
  | ["typedWithDraftShrink"] => do
    guard (headerOK header)
    guard (typedWithDraftShrinkCandidate body)
    return kind
  | ["typedChange"] => do
    guard (headerOK header)
    guard (typedChangeCandidate body)
    return kind
  | ["typedChangeKind"] => do
    guard (headerOK header)
    guard (typedChangeKindCandidate body)
    return kind
  | ["typedChangeLength"] => do
    guard (headerOK header)
    guard (typedChangeLengthCandidate body)
    return kind
  | ["typedSort"] => do
    guard (headerOK header)
    guard (typedSortCandidate body)
    return kind
  | ["typedSortExplicit"] => do
    guard (headerOK header)
    guard (typedSortExplicitCandidate body)
    return kind
  | ["typedSortValues"] => do
    guard (headerOK header)
    guard (typedSortValuesCandidate body)
    return kind
  | ["typedAnswer"] => do
    guard (headerOK header)
    guard (typedAnswerCandidate body)
    return kind
  | ["typedAnswerAny"] => do
    guard (headerOK header)
    guard (typedAnswerAnyCandidate body)
    return kind
  | ["typedAnswerBool"] => do
    guard (headerOK header)
    guard (typedAnswerBoolCandidate body)
    return kind
  | ["typedTransform"] => do
    guard (headerOK header)
    guard (typedTransformCandidate body)
    return kind
  | ["typedTransformCompare"] => do
    guard (headerOK header)
    guard (typedTransformCompareCandidate body)
    return kind
  | ["typedFilterOrder"] => do
    guard (headerOK header)
    guard (typedFilterOrderCandidate body)
    return kind
  | ["typedFilterDetach"] => do
    guard (headerOK header)
    guard (typedFilterDetachCandidate body)
    return kind
  | ["typedFilterDraftDetach"] => do
    guard (headerOK header)
    guard (typedFilterDraftDetachCandidate body)
    return kind
  | ["typedFilterDraftShrink"] => do
    guard (headerOK header)
    guard (typedFilterDraftShrinkCandidate body)
    return kind
  | ["typedReverse"] => do
    guard (headerOK header)
    guard (typedReverseCandidate body)
    return kind
  | ["typedReverseViews"] => do
    guard (headerOK header)
    guard (typedReverseViewsCandidate body)
    return kind
  | ["typedReverseLength"] => do
    guard (headerOK header)
    guard (typedReverseLengthCandidate body)
    return kind
  | ["typedSortLength"] => do
    guard (headerOK header)
    guard (typedSortLengthCandidate body)
    return kind
  | ["typedReverseProps"] => do
    guard (headerOK header)
    guard (typedReversePropsCandidate body)
    return kind
  | ["typedSortPrimitive"] => do
    guard (headerOK header)
    guard (typedSortPrimitiveCandidate body)
    return kind
  | ["typedOtherSet"] => do
    guard (headerOK header)
    guard (typedOtherSetCandidate body)
    return kind
  | ["typedSliceDetach"] => do
    guard (headerOK header)
    guard (typedSliceDetachCandidate body)
    return kind
  | ["typedWindowAlias"] => do
    guard (headerOK header)
    guard (typedWindowAliasCandidate body)
    return kind
  | ["typedWindowAliasValues"] => do
    guard (headerOK header)
    guard (typedWindowAliasValuesCandidate body)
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
