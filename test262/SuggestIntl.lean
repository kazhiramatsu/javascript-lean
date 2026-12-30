import Test262IntlProperty
import Test262IntlSurface
import Test262IntlGetter
import Test262IntlBrand
import Test262IntlBuiltin
import Test262IntlParent
import Test262IntlBound
import Test262IntlConstruction
import Test262IntlTag
import Test262IntlPrototypeData
import Test262IntlTarget
import Test262IntlOptions
import Test262IntlConversion
import Test262IntlReject
import Test262IntlOrder
import Test262IntlOrderObserver
import Test262IntlChoice
import Test262IntlDisplay
import Test262IntlResolved
import Test262IntlDisplayErrors
import Test262IntlLocaleErrors
import Test262IntlLanguageTags
import Test262IntlLocaleRange
import Test262IntlSupportedEmpty
import Test262IntlRelative
import Test262IntlRelativeMatch
import Test262IntlCanonical
import Test262IntlCanonicalEffects
import Test262IntlCanonicalReturn
import Test262IntlSupportedLists
import Test262IntlSupportedDefault
import Test262IntlSupportedOptions
import Test262IntlTaintedIndex
import Test262IntlIterable
import Test262IntlLegacy
import Test262IntlFallback
import Test262IntlSegments
import Test262IntlSegmentIndex
import Test262IntlPoisonTarget
import Test262IntlInstance
import Test262IntlLocaleLength
import Test262IntlResultOrder
import Test262IntlRangeErrors
import Test262IntlReceiverCalls
import Test262IntlInvalidOptions
import Test262IntlUnboundMethods
import Test262IntlDateErrors
import Test262IntlAvailable
import Test262IntlSupportedShape
import Test262IntlDigitOptions
import Test262IntlDigitReads
import Test262IntlDigitCoercion
import Test262IntlDecimalRound
import Test262IntlListRender
import Test262IntlLocaleInfo
import Test262IntlFirstDay
import Test262IntlProbeRecord
import Test262IntlRegion
import Test262IntlNumeral
import Test262IntlCatalogEntry
import Test262IntlCatalogShape
import Test262IntlCatalogKeys
import Test262IntlCatalogDisplay
import Test262IntlSnapshot
import Test262IntlEmptyOptions
import Test262IntlOptionBox
import Test262IntlSubclass
import Test262IntlSubclassMethod
import Test262IntlConstructorLocales
import Test262IntlKeyword
import Test262IntlUnicodeKeys
import Test262IntlPreference
import Test262IntlLanguageId
import Test262IntlTagOrder
import Test262IntlTagAlias
import Test262IntlTagBase
import Test262IntlTransform
import Test262IntlLocaleSlot
import Test262IntlLocaleOriginal
import Test262IntlSign
import Test262IntlSignParts
import Test262IntlExponent
import Test262IntlCompact
import Test262IntlGrouping
import Test262IntlGroupingOptions
import Test262IntlOptionsProjected
import Test262IntlBoundFields
import Test262IntlTestString
import Test262IntlTestOptions
import Test262IntlLocaleShapes
import Test262IntlLocaleTraps
import Test262IntlIgnored
import Lean.Data.Json

/- Select only the closed Intl profiles here. The proof worker
rechecks the original source independently of this selector. -/
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["intlConstruction"] => do
    guard (headerOK header)
    let .ok ts := IntlConstruction.lexAll body | none
    let xs ← IntlConstruction.parse ts
    guard (IntlConstruction.verify false xs)
    return kind
  | ["intlConstructionHelper"] => do
    guard (headerOK header)
    let .ok ts := IntlConstruction.lexAll body | none
    let xs ← IntlConstruction.parse ts
    guard (IntlConstruction.verify true xs)
    return kind
  | ["intlTag"] => do
    guard (headerOK header)
    let .ok ts := IntlTag.lexAll body | none
    let xs ← IntlTag.parse ts
    guard (IntlTag.verify xs)
    return kind
  | ["intlPrototypeData"] => do
    guard (headerOK header)
    let .ok ts := IntlPrototypeData.lexAll body | none
    let xs ← IntlPrototypeData.parse ts
    guard (IntlPrototypeData.verify xs)
    return kind
  | ["intlTarget"] => do
    guard (headerOK header)
    let .ok ts := IntlTarget.lexAll body | none
    let xs ← IntlTarget.parse ts
    guard (IntlTarget.verify false xs)
    return kind
  | ["intlTargetRealm"] => do
    guard (headerOK header)
    let .ok ts := IntlTarget.lexAll body | none
    let xs ← IntlTarget.parse ts
    guard (IntlTarget.verify true xs)
    return kind
  | ["intlOptions"] => do
    guard (headerOK header)
    let .ok ts := IntlOptions.lexAll body | none
    let xs ← IntlOptions.parse ts
    guard (IntlOptions.verify .main xs)
    return kind
  | ["intlOptionsPlural"] => do
    guard (headerOK header)
    let .ok ts := IntlOptions.lexAll body | none
    let xs ← IntlOptions.parse ts
    guard (IntlOptions.verify .plural xs)
    return kind
  | ["intlOptionsLocale"] => do
    guard (headerOK header)
    let .ok ts := IntlOptions.lexAll body | none
    let xs ← IntlOptions.parse ts
    guard (IntlOptions.verify .locale xs)
    return kind
  | ["intlConversion"] => do
    guard (headerOK header)
    let .ok ts := IntlConversion.lexAll body | none
    let xs ← IntlConversion.parse ts
    guard (IntlConversion.verify xs)
    return kind
  | ["intlReject"] => do
    guard (headerOK header)
    let .ok ts := IntlReject.lexAll body | none
    let xs ← IntlReject.parse ts
    guard (IntlReject.verify xs)
    return kind
  | ["intlOrder"] => do
    guard (headerOK header)
    let .ok ts := IntlOrder.lexAll body | none
    let xs ← IntlOrder.parse ts
    guard (IntlOrder.verify xs)
    return kind
  | ["intlOrderObserver"] => do
    guard (headerOK header)
    let .ok ts := IntlOrderObserver.lexAll body | none
    let xs ← IntlOrderObserver.parse ts
    guard (IntlOrderObserver.verify false xs)
    return kind
  | ["intlOrderObserverPlural"] => do
    guard (headerOK header)
    let .ok ts := IntlOrderObserver.lexAll body | none
    let xs ← IntlOrderObserver.parse ts
    guard (IntlOrderObserver.verify true xs)
    return kind
  | ["intlChoice"] => do
    guard (headerOK header)
    let .ok ts := IntlChoice.lexAll body | none
    let xs ← IntlChoice.parse ts
    guard (IntlChoice.verify xs)
    return kind
  | ["intlDisplay"] => do
    guard (headerOK header)
    let .ok ts := IntlDisplay.lexAll body | none
    let xs ← IntlDisplay.parse ts
    guard (IntlDisplay.verify xs)
    return kind
  | ["intlResolved"] => do
    guard (headerOK header)
    let .ok ts := IntlResolved.lexAll body | none
    let xs ← IntlResolved.parse ts
    guard (IntlResolved.verify xs)
    return kind
  | ["intlDisplayErrors"] => do
    guard (headerOK header)
    let .ok ts := IntlDisplayErrors.lexAll body | none
    let xs ← IntlDisplayErrors.parse ts
    guard (IntlDisplayErrors.verify xs)
    return kind
  | ["intlLocaleErrors"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleErrors.lexAll body | none
    let xs ← IntlLocaleErrors.parse ts
    guard (IntlLocaleErrors.verify xs)
    return kind
  | ["intlLanguageTags"] => do
    guard (headerOK header)
    let .ok ts := IntlLanguageTags.lexAll body | none
    let xs ← IntlLanguageTags.parse ts
    guard (IntlLanguageTags.verify false xs)
    return kind
  | ["intlLanguageTagsTable"] => do
    guard (headerOK header)
    let .ok ts := IntlLanguageTags.lexAll body | none
    let xs ← IntlLanguageTags.parse ts
    guard (IntlLanguageTags.verify true xs)
    return kind
  | ["intlLocaleRange"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleRange.lexAll body | none
    let xs ← IntlLocaleRange.parse ts
    guard (IntlLocaleRange.verify .ordinary xs)
    return kind
  | ["intlLocaleRangeWeek"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleRange.lexAll body | none
    let xs ← IntlLocaleRange.parse ts
    guard (IntlLocaleRange.verify .weekday xs)
    return kind
  | ["intlLocaleRangeVariants"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleRange.lexAll body | none
    let xs ← IntlLocaleRange.parse ts
    guard (IntlLocaleRange.verify .variants xs)
    return kind
  | ["intlSupportedEmpty"] => do
    guard (headerOK header)
    let .ok ts := IntlSupportedEmpty.lexAll body | none
    let xs ← IntlSupportedEmpty.parse ts
    guard (IntlSupportedEmpty.verify false xs)
    return kind
  | ["intlSupportedEmptyArray"] => do
    guard (headerOK header)
    let .ok ts := IntlSupportedEmpty.lexAll body | none
    let xs ← IntlSupportedEmpty.parse ts
    guard (IntlSupportedEmpty.verify true xs)
    return kind
  | ["intlRelative"] => do
    guard (headerOK header)
    let .ok ts := IntlRelative.lexAll body | none
    let xs ← IntlRelative.parse ts
    guard (IntlRelative.verify xs)
    return kind
  | ["intlRelativeMatch"] => do
    guard (headerOK header)
    let .ok ts := IntlRelativeMatch.lexAll body | none
    let xs ← IntlRelativeMatch.parse ts
    guard (IntlRelativeMatch.verify xs)
    return kind
  | ["intlCanonical"] => do
    guard (headerOK header)
    let .ok ts := IntlCanonical.lexAll body | none
    let xs ← IntlCanonical.parse ts
    guard (IntlCanonical.verify false xs)
    return kind
  | ["intlCanonicalArray"] => do
    guard (headerOK header)
    let .ok ts := IntlCanonical.lexAll body | none
    let xs ← IntlCanonical.parse ts
    guard (IntlCanonical.verify true xs)
    return kind
  | ["intlCanonicalEffects"] => do
    guard (headerOK header)
    let .ok ts := IntlCanonicalEffects.lexAll body | none
    let xs ← IntlCanonicalEffects.parse ts
    guard (IntlCanonicalEffects.verify false xs)
    return kind
  | ["intlCanonicalEffectsArray"] => do
    guard (headerOK header)
    let .ok ts := IntlCanonicalEffects.lexAll body | none
    let xs ← IntlCanonicalEffects.parse ts
    guard (IntlCanonicalEffects.verify true xs)
    return kind
  | ["intlCanonicalReturn"] => do
    guard (headerOK header)
    let .ok ts := IntlCanonicalReturn.lexAll body | none
    let xs ← IntlCanonicalReturn.parse ts
    guard (IntlCanonicalReturn.verify .plain xs)
    return kind
  | ["intlCanonicalReturnArray"] => do
    guard (headerOK header)
    let .ok ts := IntlCanonicalReturn.lexAll body | none
    let xs ← IntlCanonicalReturn.parse ts
    guard (IntlCanonicalReturn.verify .array xs)
    return kind
  | ["intlCanonicalReturnProperty"] => do
    guard (headerOK header)
    let .ok ts := IntlCanonicalReturn.lexAll body | none
    let xs ← IntlCanonicalReturn.parse ts
    guard (IntlCanonicalReturn.verify .property xs)
    return kind
  | ["intlSupportedLists"] => do
    guard (headerOK header)
    let .ok ts := IntlSupportedLists.lexAll body | none
    let xs ← IntlSupportedLists.parse ts
    guard (IntlSupportedLists.verify xs)
    return kind
  | ["intlSupportedDefault"] => do
    guard (headerOK header)
    let .ok ts := IntlSupportedDefault.lexAll body | none
    let xs ← IntlSupportedDefault.parse ts
    guard (IntlSupportedDefault.verify xs)
    return kind
  | ["intlSupportedOptions"] => do
    guard (headerOK header)
    let .ok ts := IntlSupportedOptions.lexAll body | none
    let xs ← IntlSupportedOptions.parse ts
    guard (IntlSupportedOptions.verify xs)
    return kind
  | ["intlTaintedIndex"] => do
    guard (headerOK header)
    let .ok ts := IntlTaintedIndex.lexAll body | none
    let xs ← IntlTaintedIndex.parse ts
    guard (IntlTaintedIndex.verify xs)
    return kind
  | ["intlIterable"] => do
    guard (headerOK header)
    let .ok ts := IntlIterable.lexAll body | none
    let xs ← IntlIterable.parse ts
    guard (IntlIterable.verify false xs)
    return kind
  | ["intlIterableArray"] => do
    guard (headerOK header)
    let .ok ts := IntlIterable.lexAll body | none
    let xs ← IntlIterable.parse ts
    guard (IntlIterable.verify true xs)
    return kind
  | ["intlLegacy"] => do
    guard (headerOK header)
    let .ok ts := IntlLegacy.lexAll body | none
    let xs ← IntlLegacy.parse ts
    guard (IntlLegacy.verify xs)
    return kind
  | ["intlFallback"] => do
    guard (headerOK header)
    let .ok ts := IntlFallback.lexAll body | none
    let xs ← IntlFallback.parse ts
    guard (IntlFallback.verify .base xs)
    return kind
  | ["intlFallbackProperty"] => do
    guard (headerOK header)
    let .ok ts := IntlFallback.lexAll body | none
    let xs ← IntlFallback.parse ts
    guard (IntlFallback.verify .property xs)
    return kind
  | ["intlFallbackRealm"] => do
    guard (headerOK header)
    let .ok ts := IntlFallback.lexAll body | none
    let xs ← IntlFallback.parse ts
    guard (IntlFallback.verify .realm xs)
    return kind
  | ["intlSegments"] => do
    guard (headerOK header)
    let .ok ts := IntlSegments.lexAll body | none
    let xs ← IntlSegments.parse ts
    guard (IntlSegments.verify false xs)
    return kind
  | ["intlSegmentsProperty"] => do
    guard (headerOK header)
    let .ok ts := IntlSegments.lexAll body | none
    let xs ← IntlSegments.parse ts
    guard (IntlSegments.verify true xs)
    return kind
  | ["intlSegmentIndex"] => do
    guard (headerOK header)
    let .ok ts := IntlSegmentIndex.lexAll body | none
    let xs ← IntlSegmentIndex.parse ts
    guard (IntlSegmentIndex.verify xs)
    return kind
  | ["intlPoisonTarget"] => do
    guard (headerOK header)
    let .ok ts := IntlPoisonTarget.lexAll body | none
    let xs ← IntlPoisonTarget.parse ts
    guard (IntlPoisonTarget.verify xs)
    return kind
  | ["intlInstance"] => do
    guard (headerOK header)
    let .ok ts := IntlInstance.lexAll body | none
    let xs ← IntlInstance.parse ts
    guard (IntlInstance.verify xs)
    return kind
  | ["intlLocaleLength"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleLength.lexAll body | none
    let xs ← IntlLocaleLength.parse ts
    guard (IntlLocaleLength.verify false xs)
    return kind
  | ["intlLocaleLengthArray"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleLength.lexAll body | none
    let xs ← IntlLocaleLength.parse ts
    guard (IntlLocaleLength.verify true xs)
    return kind
  | ["intlResultOrder"] => do
    guard (headerOK header)
    let .ok ts := IntlResultOrder.lexAll body | none
    let xs ← IntlResultOrder.parse ts
    guard (IntlResultOrder.verify .direct xs)
    return kind
  | ["intlResultOrderExtensions"] => do
    guard (headerOK header)
    let .ok ts := IntlResultOrder.lexAll body | none
    let xs ← IntlResultOrder.parse ts
    guard (IntlResultOrder.verify .extensions xs)
    return kind
  | ["intlResultOrderMatched"] => do
    guard (headerOK header)
    let .ok ts := IntlResultOrder.lexAll body | none
    let xs ← IntlResultOrder.parse ts
    guard (IntlResultOrder.verify .matched xs)
    return kind
  | ["intlResultOrderNotation"] => do
    guard (headerOK header)
    let .ok ts := IntlResultOrder.lexAll body | none
    let xs ← IntlResultOrder.parse ts
    guard (IntlResultOrder.verify .notation xs)
    return kind
  | ["intlRangeErrors"] => do
    guard (headerOK header)
    let .ok ts := IntlRangeErrors.lexAll body | none
    let xs ← IntlRangeErrors.parse ts
    guard (IntlRangeErrors.verify xs)
    return kind
  | ["intlReceiverCalls"] => do
    guard (headerOK header)
    let .ok ts := IntlReceiverCalls.lexAll body | none
    let xs ← IntlReceiverCalls.parse ts
    guard (IntlReceiverCalls.verify xs)
    return kind
  | ["intlInvalidOptions"] => do
    guard (headerOK header)
    let .ok ts := IntlInvalidOptions.lexAll body | none
    let xs ← IntlInvalidOptions.parse ts
    guard (IntlInvalidOptions.verify xs)
    return kind
  | ["intlUnboundMethods"] => do
    guard (headerOK header)
    let .ok ts := IntlUnboundMethods.lexAll body | none
    let xs ← IntlUnboundMethods.parse ts
    guard (IntlUnboundMethods.verify xs)
    return kind
  | ["intlDateErrors"] => do
    guard (headerOK header)
    let .ok ts := IntlDateErrors.lexAll body | none
    let xs ← IntlDateErrors.parse ts
    guard (IntlDateErrors.verify xs)
    return kind
  | ["intlAvailable"] => do
    guard (headerOK header)
    let .ok ts := IntlAvailable.lexAll body | none
    let xs ← IntlAvailable.parse ts
    guard (IntlAvailable.verify false xs)
    return kind
  | ["intlAvailableHelper"] => do
    guard (headerOK header)
    let .ok ts := IntlAvailable.lexAll body | none
    let xs ← IntlAvailable.parse ts
    guard (IntlAvailable.verify true xs)
    return kind
  | ["intlSupportedShape"] => do
    guard (headerOK header)
    let .ok ts := IntlSupportedShape.lexAll body | none
    let xs ← IntlSupportedShape.parse ts
    guard (IntlSupportedShape.verify false xs)
    return kind
  | ["intlSupportedSpecific"] => do
    guard (headerOK header)
    let .ok ts := IntlSupportedShape.lexAll body | none
    let xs ← IntlSupportedShape.parse ts
    guard (IntlSupportedShape.verify true xs)
    return kind
  | ["intlDigitOptions"] => do
    guard (headerOK header)
    let .ok ts := IntlDigitOptions.lexAll body | none
    let xs ← IntlDigitOptions.parse ts
    guard (IntlDigitOptions.verify xs)
    return kind
  | ["intlDigitReads"] => do
    guard (headerOK header)
    let .ok ts := IntlDigitReads.lexAll body | none
    let xs ← IntlDigitReads.parse ts
    guard (IntlDigitReads.verify xs)
    return kind
  | ["intlDigitCoercion"] => do
    guard (headerOK header)
    let .ok ts := IntlDigitCoercion.lexAll body | none
    let xs ← IntlDigitCoercion.parse ts
    guard (IntlDigitCoercion.verify xs)
    return kind
  | ["intlDecimalRound"] => do
    guard (headerOK header)
    let .ok ts := IntlDecimalRound.lexAll body | none
    let xs ← IntlDecimalRound.parse ts
    guard (IntlDecimalRound.verify xs)
    return kind
  | ["intlListRender"] => do
    guard (headerOK header)
    let .ok ts := IntlListRender.lexAll body | none
    let xs ← IntlListRender.parse ts
    guard (IntlListRender.verify xs)
    return kind
  | ["intlLocaleInfo"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleInfo.lexAll body | none
    let xs ← IntlLocaleInfo.parse ts
    guard (IntlLocaleInfo.verify .shape xs)
    return kind
  | ["intlLocaleInfoCompare"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleInfo.lexAll body | none
    let xs ← IntlLocaleInfo.parse ts
    guard (IntlLocaleInfo.verify .compare xs)
    return kind
  | ["intlLocaleInfoData"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleInfo.lexAll body | none
    let xs ← IntlLocaleInfo.parse ts
    guard (IntlLocaleInfo.verify .nonempty xs)
    return kind
  | ["intlFirstDay"] => do
    guard (headerOK header)
    let .ok ts := IntlFirstDay.lexAll body | none
    let xs ← IntlFirstDay.parse ts
    guard (IntlFirstDay.verify xs)
    return kind
  | ["intlProbeRecord"] => do
    guard (headerOK header)
    let .ok ts := IntlProbeRecord.lexAll body | none
    let xs ← IntlProbeRecord.parse ts
    guard (IntlProbeRecord.verify false xs)
    return kind
  | ["intlProbeRecordData"] => do
    guard (headerOK header)
    let .ok ts := IntlProbeRecord.lexAll body | none
    let xs ← IntlProbeRecord.parse ts
    guard (IntlProbeRecord.verify true xs)
    return kind
  | ["intlRegion"] => do
    guard (headerOK header)
    let .ok ts := IntlRegion.lexAll body | none
    let xs ← IntlRegion.parse ts
    guard (IntlRegion.verify xs)
    return kind
  | ["intlNumeral"] => do
    guard (headerOK header)
    let .ok ts := IntlNumeral.lexAll body | none
    let xs ← IntlNumeral.parse ts
    guard (IntlNumeral.verify xs)
    return kind
  | ["intlCatalogEntry"] => do
    guard (headerOK header)
    let .ok ts := IntlCatalogEntry.lexAll body | none
    let xs ← IntlCatalogEntry.parse ts
    guard (IntlCatalogEntry.verify false xs)
    return kind
  | ["intlCatalogEntryHelper"] => do
    guard (headerOK header)
    let .ok ts := IntlCatalogEntry.lexAll body | none
    let xs ← IntlCatalogEntry.parse ts
    guard (IntlCatalogEntry.verify true xs)
    return kind
  | ["intlCatalogShape"] => do
    guard (headerOK header)
    let .ok ts := IntlCatalogShape.lexAll body | none
    let xs ← IntlCatalogShape.parse ts
    guard (IntlCatalogShape.verify false xs)
    return kind
  | ["intlCatalogShapeHelper"] => do
    guard (headerOK header)
    let .ok ts := IntlCatalogShape.lexAll body | none
    let xs ← IntlCatalogShape.parse ts
    guard (IntlCatalogShape.verify true xs)
    return kind
  | ["intlCatalogKeys"] => do
    guard (headerOK header)
    let .ok ts := IntlCatalogKeys.lexAll body | none
    let xs ← IntlCatalogKeys.parse ts
    guard (IntlCatalogKeys.verify false xs)
    return kind
  | ["intlCatalogKeysCompare"] => do
    guard (headerOK header)
    let .ok ts := IntlCatalogKeys.lexAll body | none
    let xs ← IntlCatalogKeys.parse ts
    guard (IntlCatalogKeys.verify true xs)
    return kind
  | ["intlCatalogDisplay"] => do
    guard (headerOK header)
    let .ok ts := IntlCatalogDisplay.lexAll body | none
    let xs ← IntlCatalogDisplay.parse ts
    guard (IntlCatalogDisplay.verify .currency xs)
    return kind
  | ["intlCatalogDisplayHelper"] => do
    guard (headerOK header)
    let .ok ts := IntlCatalogDisplay.lexAll body | none
    let xs ← IntlCatalogDisplay.parse ts
    guard (IntlCatalogDisplay.verify .calendar xs)
    return kind
  | ["intlCatalogDisplayCollation"] => do
    guard (headerOK header)
    let .ok ts := IntlCatalogDisplay.lexAll body | none
    let xs ← IntlCatalogDisplay.parse ts
    guard (IntlCatalogDisplay.verify .collation xs)
    return kind
  | ["intlCatalogDisplayZone"] => do
    guard (headerOK header)
    let .ok ts := IntlCatalogDisplay.lexAll body | none
    let xs ← IntlCatalogDisplay.parse ts
    guard (IntlCatalogDisplay.verify .zone xs)
    return kind
  | ["intlSnapshot"] => do
    guard (headerOK header)
    let .ok ts := IntlSnapshot.lexAll body | none
    let xs ← IntlSnapshot.parse ts
    guard (IntlSnapshot.verify false xs)
    return kind
  | ["intlSnapshotProperty"] => do
    guard (headerOK header)
    let .ok ts := IntlSnapshot.lexAll body | none
    let xs ← IntlSnapshot.parse ts
    guard (IntlSnapshot.verify true xs)
    return kind
  | ["intlEmptyOptions"] => do
    guard (headerOK header)
    let .ok ts := IntlEmptyOptions.lexAll body | none
    let xs ← IntlEmptyOptions.parse ts
    guard (IntlEmptyOptions.verify .plain xs)
    return kind
  | ["intlEmptyOptionsPlural"] => do
    guard (headerOK header)
    let .ok ts := IntlEmptyOptions.lexAll body | none
    let xs ← IntlEmptyOptions.parse ts
    guard (IntlEmptyOptions.verify .plural xs)
    return kind
  | ["intlEmptyOptionsYear"] => do
    guard (headerOK header)
    let .ok ts := IntlEmptyOptions.lexAll body | none
    let xs ← IntlEmptyOptions.parse ts
    guard (IntlEmptyOptions.verify .year xs)
    return kind
  | ["intlOptionBox"] => do
    guard (headerOK header)
    let .ok ts := IntlOptionBox.lexAll body | none
    let xs ← IntlOptionBox.parse ts
    guard (IntlOptionBox.verify xs)
    return kind
  | ["intlSubclass"] => do
    guard (headerOK header)
    let .ok ts := IntlSubclass.lexAll body | none
    let xs ← IntlSubclass.parse ts
    guard (IntlSubclass.verify false xs)
    return kind
  | ["intlSubclassCompare"] => do
    guard (headerOK header)
    let .ok ts := IntlSubclass.lexAll body | none
    let xs ← IntlSubclass.parse ts
    guard (IntlSubclass.verify true xs)
    return kind
  | ["intlSubclassMethod"] => do
    guard (headerOK header)
    let .ok ts := IntlSubclassMethod.lexAll body | none
    let xs ← IntlSubclassMethod.parse ts
    guard (IntlSubclassMethod.verify xs)
    return kind
  | ["intlConstructorLocales"] => do
    guard (headerOK header)
    let .ok ts := IntlConstructorLocales.lexAll body | none
    let xs ← IntlConstructorLocales.parse ts
    guard (IntlConstructorLocales.verify xs)
    return kind
  | ["intlKeyword"] | ["intlKeywordDifference"] => do
    guard (headerOK header)
    let .ok ts := IntlKeyword.lexAll body | none
    let xs ← IntlKeyword.parse ts
    guard (IntlKeyword.verify xs)
    return kind
  | ["intlUnicodeKeys"] | ["intlUnicodeKeysDifference"] => do
    guard (headerOK header)
    let .ok ts := IntlUnicodeKeys.lexAll body | none
    let xs ← IntlUnicodeKeys.parse ts
    guard (IntlUnicodeKeys.verify xs)
    return kind
  | ["intlPreference"] => do
    guard (headerOK header)
    let .ok ts := IntlPreference.lexAll body | none
    let xs ← IntlPreference.parse ts
    guard (IntlPreference.verify false xs)
    return kind
  | ["intlPreferenceFeature"] => do
    guard (headerOK header)
    let .ok ts := IntlPreference.lexAll body | none
    let xs ← IntlPreference.parse ts
    guard (IntlPreference.verify true xs)
    return kind
  | ["intlLanguageId"] => do
    guard (headerOK header)
    let .ok ts := IntlLanguageId.lexAll body | none
    let xs ← IntlLanguageId.parse ts
    guard (IntlLanguageId.verify xs)
    return kind
  | ["intlTagOrder"] => do
    guard (headerOK header)
    let .ok ts := IntlTagOrder.lexAll body | none
    let xs ← IntlTagOrder.parse ts
    guard (IntlTagOrder.verify xs)
    return kind
  | ["intlTagAlias"] => do
    guard (headerOK header)
    let .ok ts := IntlTagAlias.lexAll body | none
    let xs ← IntlTagAlias.parse ts
    guard (IntlTagAlias.verify .common xs)
    return kind
  | ["intlTagAliasRegion"] => do
    guard (headerOK header)
    let .ok ts := IntlTagAlias.lexAll body | none
    let xs ← IntlTagAlias.parse ts
    guard (IntlTagAlias.verify .region xs)
    return kind
  | ["intlTagAliasZone"] => do
    guard (headerOK header)
    let .ok ts := IntlTagAlias.lexAll body | none
    let xs ← IntlTagAlias.parse ts
    guard (IntlTagAlias.verify .zone xs)
    return kind
  | ["intlTagAliasYes"] => do
    guard (headerOK header)
    let .ok ts := IntlTagAlias.lexAll body | none
    let xs ← IntlTagAlias.parse ts
    guard (IntlTagAlias.verify .yes xs)
    return kind
  | ["intlTagBase"] => do
    guard (headerOK header)
    let .ok ts := IntlTagBase.lexAll body | none
    let xs ← IntlTagBase.parse ts
    guard (IntlTagBase.verify xs)
    return kind
  | ["intlTransform"] => do
    guard (headerOK header)
    let .ok ts := IntlTransform.lexAll body | none
    let xs ← IntlTransform.parse ts
    guard (IntlTransform.verify false xs)
    return kind
  | ["intlTransformRFC"] => do
    guard (headerOK header)
    let .ok ts := IntlTransform.lexAll body | none
    let xs ← IntlTransform.parse ts
    guard (IntlTransform.verify true xs)
    return kind
  | ["intlLocaleSlot"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleSlot.lexAll body | none
    let xs ← IntlLocaleSlot.parse ts
    guard (IntlLocaleSlot.verify false xs)
    return kind
  | ["intlLocaleSlotArray"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleSlot.lexAll body | none
    let xs ← IntlLocaleSlot.parse ts
    guard (IntlLocaleSlot.verify true xs)
    return kind
  | ["intlLocaleOriginal"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleOriginal.lexAll body | none
    let xs ← IntlLocaleOriginal.parse ts
    guard (IntlLocaleOriginal.verify xs)
    return kind
  | ["intlSign"] => do
    guard (headerOK header)
    let .ok ts := IntlSign.lexAll body | none
    let xs ← IntlSign.parse ts
    guard (IntlSign.verify xs)
    return kind
  | ["intlSignParts"] => do
    guard (headerOK header)
    let .ok ts := IntlSignParts.lexAll body | none
    let xs ← IntlSignParts.parse ts
    guard (IntlSignParts.verify xs)
    return kind
  | ["intlExponent"] => do
    guard (headerOK header)
    let .ok ts := IntlExponent.lexAll body | none
    let xs ← IntlExponent.parse ts
    guard (IntlExponent.verify xs)
    return kind
  | ["intlCompact"] => do
    guard (headerOK header)
    let .ok ts := IntlCompact.lexAll body | none
    let xs ← IntlCompact.parse ts
    guard (IntlCompact.verify xs)
    return kind
  | ["intlGrouping"] => do
    guard (headerOK header)
    let .ok ts := IntlGrouping.lexAll body | none
    let xs ← IntlGrouping.parse ts
    guard (IntlGrouping.verify xs)
    return kind
  | ["intlGroupingOptions"] => do
    guard (headerOK header)
    let .ok ts := IntlGroupingOptions.lexAll body | none
    let xs ← IntlGroupingOptions.parse ts
    guard (IntlGroupingOptions.verify xs)
    return kind
  | ["intlOptionsProjected"] => do
    guard (headerOK header)
    let .ok ts := IntlOptionsProjected.lexAll body | none
    let xs ← IntlOptionsProjected.parse ts
    guard (IntlOptionsProjected.verify false xs)
    return kind
  | ["intlOptionsProjectedProperty"] => do
    guard (headerOK header)
    let .ok ts := IntlOptionsProjected.lexAll body | none
    let xs ← IntlOptionsProjected.parse ts
    guard (IntlOptionsProjected.verify true xs)
    return kind
  | ["intlBoundFields"] => do
    guard (headerOK header)
    let .ok ts := IntlBoundFields.lexAll body | none
    let xs ← IntlBoundFields.parse ts
    guard (IntlBoundFields.verify .plain xs)
    return kind
  | ["intlBoundFieldsProperty"] => do
    guard (headerOK header)
    let .ok ts := IntlBoundFields.lexAll body | none
    let xs ← IntlBoundFields.parse ts
    guard (IntlBoundFields.verify .property xs)
    return kind
  | ["intlBoundFieldsArray"] => do
    guard (headerOK header)
    let .ok ts := IntlBoundFields.lexAll body | none
    let xs ← IntlBoundFields.parse ts
    guard (IntlBoundFields.verify .array xs)
    return kind
  | ["intlTestString"] => do
    guard (headerOK header)
    let .ok ts := IntlTestString.lexAll body | none
    let xs ← IntlTestString.parse ts
    guard (IntlTestString.verify xs)
    return kind
  | ["intlTestOptions"] => do
    guard (headerOK header)
    let .ok ts := IntlTestOptions.lexAll body | none
    let xs ← IntlTestOptions.parse ts
    guard (IntlTestOptions.verify xs)
    return kind
  | ["intlLocaleShapes"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleShapes.lexAll body | none
    let xs ← IntlLocaleShapes.parse ts
    guard (IntlLocaleShapes.verify xs)
    return kind
  | ["intlLocaleTraps"] => do
    guard (headerOK header)
    let .ok ts := IntlLocaleTraps.lexAll body | none
    let xs ← IntlLocaleTraps.parse ts
    guard (IntlLocaleTraps.verify xs)
    return kind
  | ["intlIgnored"] => do
    guard (headerOK header)
    let .ok ts := IntlIgnored.lexAll body | none
    let xs ← IntlIgnored.parse ts
    guard (IntlIgnored.verify xs)
    return kind
  | ["intlSurface"] => do
    guard (headerOK header)
    let .ok ts := IntlSurface.lexAll body | none
    let p ← IntlSurface.parse ts
    guard (IntlSurface.check p)
    return kind
  | ["intlGetter"] => do
    guard (headerOK header)
    let .ok ts := IntlGetter.lexAll body | none
    let p ← IntlGetter.parse ts
    guard (IntlGetter.check p)
    return kind
  | ["intlBrand"] => do
    guard (headerOK header)
    let .ok ts := IntlBrand.lexAll body | none
    let p ← IntlBrand.parse ts
    guard (IntlBrand.check p)
    return kind
  | ["intlBuiltin"] | ["intlBuiltinHelper"] => do
    guard (headerOK header)
    let .ok ts := IntlBuiltin.lexAll body | none
    if kind == "intlBuiltin" then
      if let some p := IntlParent.parse ts then
        if IntlParent.check p then return "intlParent"
    else
      if let some p := IntlBound.parse ts then
        if IntlBound.check p then return "intlBound"
    let p ← IntlBuiltin.parse ts
    guard (IntlBuiltin.check (kind == "intlBuiltinHelper") p)
    return kind
  | ["intlParent"] => do
    guard (headerOK header)
    let .ok ts := IntlParent.lexAll body | none
    let p ← IntlParent.parse ts
    guard (IntlParent.check p)
    return kind
  | ["intlBound"] => do
    guard (headerOK header)
    let .ok ts := IntlBound.lexAll body | none
    let p ← IntlBound.parse ts
    guard (IntlBound.check p)
    return kind
  | ["intlProperty"] => do
    guard (headerOK header)
    if let .ok ts := IntlGetter.lexAll body then
      if let some p := IntlGetter.parse ts then
        if IntlGetter.check p then return "intlGetter"
    if let .ok ts := IntlSurface.lexAll body then
      if let some p := IntlSurface.parse ts then
        if IntlSurface.check p then return "intlSurface"
    let .ok ts := IntlProperty.lexAll body | none
    let p ← IntlProperty.parse ts
    guard (IntlProperty.check p)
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
