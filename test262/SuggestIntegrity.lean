import Test262DescriptorDiagnostic
import Test262DescriptorSetter
import Test262DescriptorSymbol
import Test262DescriptorCapture
import Test262DescriptorBagArguments
import Test262DescriptorIntrinsicSlot
import Test262DescriptorGlobalSlot
import Test262PrototypeImmutable
import Test262EnumerateOwn
import Test262EnumerateIntrinsic
import Test262EnumerateArguments
import Test262EnumerateOrderMap
import Test262EnumerateValuesRecord
import Test262EnumerateTrapMap
import Test262EnumerateTrapMissing
import Test262EnumerateTrapKeys
import Test262ProxyLineage
import Test262PropertyNaN
import Test262ErrorIntegrity
import Test262EnumerateOwnFlag
import Test262PrototypeInstance
import Test262DescriptorRepeat
import Test262FunctionDescriptor
import Test262EnumerateIntrinsicIndex
import Test262EnumerateGlobalMap
import Test262FunctionConsistency
import Test262RegExpConsistency
import Test262ObjectPrototypeCall
import Test262ArrayLengthRestore
import Test262ArrayConfigGuard
import Test262ArrayHiddenIndex
import Test262ArrayPrototypeIndex
import Test262ArrayWritableProbe
import Test262ObjectPreventGrowth
import Test262DateInheritedProperty
import Test262GlobalLockedShadow
import Test262DateObjectIdentity
import Test262ArgumentBagTag
import Test262GlobalBagFailure
import Test262ErrorReceiverBag
import Test262ErrorCreateCopy
import Test262DocumentFormHook
import Test262DateAppearance
import Test262DateConstantUse
import Test262DatePoison
import Test262DateForward
import Test262DateRelative
import Test262DateStatics
import Test262DateUtc
import Test262DatePrecision
import Test262DateCopy
import Test262DateFieldStop
import Test262DateFieldLog
import Test262DateSetGrid
import Test262DateInstantProperty
import Test262DateInstantConstructor
import Test262DateInstantBrand
import Test262DateInstant
import Test262DateHint
import Test262DateHintReject
import Test262DateUnbound
import Test262DateJSONAbrupt
import Test262DateJSONTrack
import Test262DateJSONBox
import Test262DateISO
import Test262DateNoSlot
import Test262DateTimeClipValue
import Test262DateLocalISO
import Test262DateJSONResult
import Test262DateDisplayInvalid
import Test262DateEnglish
import Test262DateDisplayYear
import Test262DateDisplayYearZone
import Test262DateParseLimit
import Test262DateReduced
import Test262ProxyForward
import Test262DateCoercion
import Test262ProxyDelegate
import Test262DateArgumentThrow
import Test262DateArgumentLog
import Test262ProxyQuery
import Test262DateArgumentObject
import Test262DateArgumentBypass
import Test262DateCallType
import Test262DateSubclass
import Test262ProxyUpdate
import Test262DatePattern
import Test262ProxyRemove
import Test262DatePatternZone
import Test262ProxyInspect
import Test262DateYearZero
import Test262ProxyNames
import Test262DateRoundTrip
import Test262ProxyRevoke
import Test262StringPatternSearch
import Test262StringPatternMatch
import Test262StringPatternCursor
import Test262StringPatternObject
import Test262StringPatternBorrow
import Test262StringPatternTemplate
import Test262StringPatternCallback
import Test262StringPatternOrder
import Test262StringCodes
import Test262StringCodeUnits
import Test262StringCodeAlias
import Test262StringCodeGetter
import Test262StringCodeZero
import Test262StringCodeHooks
import Test262StringRaw
import Test262StringRawGetter
import Test262StringRawTag
import Test262StringPatternPair
import Test262StringPatternDirect
import Test262StringReplacePlain
import Test262StringReplaceConstruct
import Test262StringReplaceGlobal
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["descriptorDiagnostic"] => do
    guard (headerOK header)
    let .ok ts := DescriptorDiagnostic.lexAll body | none
    let p ← DescriptorDiagnostic.parse ts
    guard (DescriptorDiagnostic.check p)
    return kind
  | ["descriptorSetter"] => do
    guard (headerOK header)
    let .ok ts := DescriptorSetter.lexAll body | none
    let p ← DescriptorSetter.parse ts
    guard (DescriptorSetter.check p)
    return kind
  | ["descriptorSymbol",mode] => do
    let m ← match mode with
      | "both" => some Destructuring.Write.Modes.both
      | "strict" => some Destructuring.Write.Modes.strict
      | "sloppy" => some Destructuring.Write.Modes.sloppy
      | _ => none
    guard (headerOK header)
    let .ok ts := DescriptorSymbol.lexAll body | none
    let p ← DescriptorSymbol.parse ts
    guard (DescriptorSymbol.check m p)
    return "descriptorSymbol"
  | ["descriptorCapture"] | ["descriptorCaptureHelper"] => do
    guard (headerOK header)
    let .ok ts := DescriptorCapture.lexAll body | none
    let p ← DescriptorCapture.parse ts
    guard (DescriptorCapture.check (kind == "descriptorCaptureHelper") p)
    return kind
  | ["descriptorBagArguments"] | ["descriptorBagArgumentsHelper"] => do
    guard (headerOK header)
    let .ok ts := DescriptorBagArguments.lexAll body | none
    let p ← DescriptorBagArguments.parse ts
    guard (DescriptorBagArguments.check (kind == "descriptorBagArgumentsHelper") p)
    return kind
  | ["descriptorIntrinsicSlot"] | ["descriptorIntrinsicSlotHelper"] => do
    guard (headerOK header)
    let .ok ts := DescriptorIntrinsicSlot.lexAll body | none
    let p ← DescriptorIntrinsicSlot.parse ts
    guard (DescriptorIntrinsicSlot.check (kind == "descriptorIntrinsicSlotHelper") p)
    return kind
  | ["descriptorGlobalSlot"] | ["descriptorGlobalSlotHelper"] => do
    guard (headerOK header)
    let .ok ts := DescriptorGlobalSlot.lexAll body | none
    let p ← DescriptorGlobalSlot.parse ts
    guard (DescriptorGlobalSlot.check (kind == "descriptorGlobalSlotHelper") p)
    return kind
  | ["prototypeImmutable"] => do
    guard (headerOK header)
    let .ok ts := PrototypeImmutable.lexAll body | none
    let p ← PrototypeImmutable.parse ts
    guard (PrototypeImmutable.check p)
    return kind
  | ["enumerateOwn"] => do
    guard (headerOK header)
    let .ok ts := EnumerateOwn.lexAll body | none
    let p ← EnumerateOwn.parse ts
    guard (EnumerateOwn.check p)
    return kind
  | ["enumerateIntrinsic"] => do
    guard (headerOK header)
    let .ok ts := EnumerateIntrinsic.lexAll body | none
    let p ← EnumerateIntrinsic.parse ts
    guard (EnumerateIntrinsic.check p)
    return kind
  | ["enumerateArguments"] => do
    guard (headerOK header)
    let .ok ts := EnumerateArguments.lexAll body | none
    let p ← EnumerateArguments.parse ts
    guard (EnumerateArguments.check p)
    return kind
  | ["enumerateOrderMap"] => do
    guard (headerOK header)
    let .ok ts := EnumerateOrderMap.lexAll body | none
    let p ← EnumerateOrderMap.parse ts
    guard (EnumerateOrderMap.check p)
    return kind
  | ["enumerateValuesRecord"] => do
    guard (headerOK header)
    let .ok ts := EnumerateValuesRecord.lexAll body | none
    let p ← EnumerateValuesRecord.parse ts
    guard (EnumerateValuesRecord.check p)
    return kind
  | ["enumerateTrapMap"] => do
    guard (headerOK header)
    let .ok ts := EnumerateTrapMap.lexAll body | none
    let p ← EnumerateTrapMap.parse ts
    guard (EnumerateTrapMap.check p)
    return kind
  | ["enumerateTrapMissing"] => do
    guard (headerOK header)
    let .ok ts := EnumerateTrapMissing.lexAll body | none
    let p ← EnumerateTrapMissing.parse ts
    guard (EnumerateTrapMissing.check p)
    return kind
  | ["enumerateTrapKeys"] => do
    guard (headerOK header)
    let .ok ts := EnumerateTrapKeys.lexAll body | none
    let p ← EnumerateTrapKeys.parse ts
    guard (EnumerateTrapKeys.check p)
    return kind
  | ["proxyLineage"] => do
    guard (headerOK header)
    let .ok ts := ProxyLineage.lexAll body | none
    let p ← ProxyLineage.parse ts
    guard (ProxyLineage.check p)
    return kind
  | ["propertyNaN"] => do
    guard (headerOK header)
    let .ok ts := PropertyNaN.lexAll body | none
    let p ← PropertyNaN.parse ts
    guard (PropertyNaN.check p)
    return kind
  | ["errorIntegrity"] => do
    guard (headerOK header)
    let .ok ts := ErrorIntegrity.lexAll body | none
    let p ← ErrorIntegrity.parse ts
    guard (ErrorIntegrity.check p)
    return kind
  | ["enumerateOwnFlag"] => do
    guard (headerOK header)
    let .ok ts := EnumerateOwnFlag.lexAll body | none
    let p ← EnumerateOwnFlag.parse ts
    guard (EnumerateOwnFlag.check p)
    return kind
  | ["prototypeInstance"] => do
    guard (headerOK header)
    let .ok ts := PrototypeInstance.lexAll body | none
    let p ← PrototypeInstance.parse ts
    guard (PrototypeInstance.check p)
    return kind
  | ["descriptorRepeat"] => do
    guard (headerOK header)
    let .ok ts := DescriptorRepeat.lexAll body | none
    let p ← DescriptorRepeat.parse ts
    guard (DescriptorRepeat.check p)
    return kind
  | ["functionDescriptor"] | ["functionDescriptorDynamic"] => do
    guard (headerOK header)
    let .ok ts := FunctionDescriptor.lexAll body | none
    let p ← FunctionDescriptor.parse ts
    guard (FunctionDescriptor.check (kind == "functionDescriptorDynamic") p)
    return kind
  | ["enumerateIntrinsicIndex"] => do
    guard (headerOK header)
    let .ok ts := EnumerateIntrinsicIndex.lexAll body | none
    let p ← EnumerateIntrinsicIndex.parse ts
    guard (EnumerateIntrinsicIndex.check p)
    return kind
  | ["enumerateGlobalMap"] => do
    guard (headerOK header)
    let .ok ts := EnumerateGlobalMap.lexAll body | none
    let p ← EnumerateGlobalMap.parse ts
    guard (EnumerateGlobalMap.check p)
    return kind
  | ["functionConsistency"] => do
    guard (headerOK header)
    let .ok ts := FunctionConsistency.lexAll body | none
    let p ← FunctionConsistency.parse ts
    guard (FunctionConsistency.check p)
    return kind
  | ["regExpConsistency"] => do
    guard (headerOK header)
    let .ok ts := RegExpConsistency.lexAll body | none
    let p ← RegExpConsistency.parse ts
    guard (RegExpConsistency.check p)
    return kind
  | ["objectPrototypeCall"] => do
    guard (headerOK header)
    let .ok ts := ObjectPrototypeCall.lexAll body | none
    let p ← ObjectPrototypeCall.parse ts
    guard (ObjectPrototypeCall.check p)
    return kind
  | ["arrayLengthRestore"] => do
    guard (headerOK header)
    let .ok ts := ArrayLengthRestore.lexAll body | none
    let p ← ArrayLengthRestore.parse ts
    guard (ArrayLengthRestore.check p)
    return kind
  | ["arrayConfigGuard"] => do
    guard (headerOK header)
    let .ok ts := ArrayConfigGuard.lexAll body | none
    let p ← ArrayConfigGuard.parse ts
    guard (ArrayConfigGuard.check p)
    return kind
  | ["arrayHiddenIndex"] => do
    guard (headerOK header)
    let .ok ts := ArrayHiddenIndex.lexAll body | none
    let p ← ArrayHiddenIndex.parse ts
    guard (ArrayHiddenIndex.check p)
    return kind
  | ["arrayPrototypeIndex"] => do
    guard (headerOK header)
    let .ok ts := ArrayPrototypeIndex.lexAll body | none
    let p ← ArrayPrototypeIndex.parse ts
    guard (ArrayPrototypeIndex.check p)
    return kind
  | ["arrayWritableProbe"] => do
    guard (headerOK header)
    let .ok ts := ArrayWritableProbe.lexAll body | none
    let p ← ArrayWritableProbe.parse ts
    guard (ArrayWritableProbe.check p)
    return kind
  | ["objectPreventGrowth"] => do
    guard (headerOK header)
    let .ok ts := ObjectPreventGrowth.lexAll body | none
    let p ← ObjectPreventGrowth.parse ts
    guard (ObjectPreventGrowth.check p)
    return kind
  | ["dateInheritedProperty"] => do
    guard (headerOK header)
    let .ok ts := DateInheritedProperty.lexAll body | none
    let p ← DateInheritedProperty.parse ts
    guard (DateInheritedProperty.check p)
    return kind
  | ["globalLockedShadow"] => do
    guard (headerOK header)
    let .ok ts := GlobalLockedShadow.lexAll body | none
    let p ← GlobalLockedShadow.parse ts
    guard (GlobalLockedShadow.check p)
    return kind
  | ["dateObjectIdentity"] => do
    guard (headerOK header)
    let .ok ts := DateObjectIdentity.lexAll body | none
    let p ← DateObjectIdentity.parse ts
    guard (DateObjectIdentity.check p)
    return kind
  | ["argumentBagTag"] => do
    guard (headerOK header)
    let .ok ts := ArgumentBagTag.lexAll body | none
    let p ← ArgumentBagTag.parse ts
    guard (ArgumentBagTag.check p)
    return kind
  | ["globalBagFailure"] => do
    guard (headerOK header)
    let .ok ts := GlobalBagFailure.lexAll body | none
    let p ← GlobalBagFailure.parse ts
    guard (GlobalBagFailure.check p)
    return kind
  | ["errorReceiverBag"] => do
    guard (headerOK header)
    let .ok ts := ErrorReceiverBag.lexAll body | none
    let p ← ErrorReceiverBag.parse ts
    guard (ErrorReceiverBag.check p)
    return kind
  | ["errorCreateCopy"] => do
    guard (headerOK header)
    let .ok ts := ErrorCreateCopy.lexAll body | none
    let p ← ErrorCreateCopy.parse ts
    guard (ErrorCreateCopy.check p)
    return kind
  | ["documentFormHook"] => do
    guard (headerOK header)
    let .ok ts := DocumentFormHook.lexAll body | none
    let p ← DocumentFormHook.parse ts
    guard (DocumentFormHook.check p)
    return kind
  | ["dateAppearance"] => do
    guard (headerOK header)
    let .ok ts := DateAppearance.lexAll body | none
    let p ← DateAppearance.parse ts
    guard (DateAppearance.check p)
    return kind
  | ["dateConstantUse"] => do
    guard (headerOK header)
    let .ok ts := DateConstantUse.lexAll body | none
    let p ← DateConstantUse.parse ts
    guard (DateConstantUse.check p)
    return kind
  | ["datePoison"] => do
    guard (headerOK header)
    let .ok ts := DatePoison.lexAll body | none
    let p ← DatePoison.parse ts
    guard (DatePoison.check p)
    return kind
  | ["dateForward"] => do
    guard (headerOK header)
    let .ok ts := DateForward.lexAll body | none
    let p ← DateForward.parse ts
    guard (DateForward.check p)
    return kind
  | ["dateRelative"] => do
    guard (headerOK header)
    let .ok ts := DateRelative.lexAll body | none
    let p ← DateRelative.parse ts
    guard (DateRelative.check p)
    return kind
  | ["dateStatics"] => do
    guard (headerOK header)
    let .ok ts := DateStatics.lexAll body | none
    let p ← DateStatics.parse ts
    guard (DateStatics.check p)
    return kind
  | ["dateUtc"] => do
    guard (headerOK header)
    let .ok ts := DateUtc.lexAll body | none
    let p ← DateUtc.parse ts
    guard (DateUtc.check p)
    return kind
  | ["datePrecision"] => do
    guard (headerOK header)
    let .ok ts := DatePrecision.lexAll body | none
    let p ← DatePrecision.parse ts
    guard (DatePrecision.check p)
    return kind
  | ["dateCopy"] => do
    guard (headerOK header)
    let .ok ts := DateCopy.lexAll body | none
    let p ← DateCopy.parse ts
    guard (DateCopy.check p)
    return kind
  | ["dateFieldStop"] => do
    guard (headerOK header)
    let .ok ts := DateFieldStop.lexAll body | none
    let p ← DateFieldStop.parse ts
    guard (DateFieldStop.check p)
    return kind
  | ["dateFieldLog"] => do
    guard (headerOK header)
    let .ok ts := DateFieldLog.lexAll body | none
    let p ← DateFieldLog.parse ts
    guard (DateFieldLog.check p)
    return kind
  | ["dateSetGrid"] => do
    guard (headerOK header)
    let .ok ts := DateSetGrid.lexAll body | none
    let p ← DateSetGrid.parse ts
    guard (DateSetGrid.check p)
    return kind
  | ["temporalDateInstantProperty"] => do
    guard (headerOK header)
    let .ok ts := DateInstantProperty.lexAll body | none
    let p ← DateInstantProperty.parse ts
    guard (DateInstantProperty.check p)
    return kind
  | ["temporalDateInstantConstructor"] => do
    guard (headerOK header)
    let .ok ts := DateInstantConstructor.lexAll body | none
    let p ← DateInstantConstructor.parse ts
    guard (DateInstantConstructor.check p)
    return kind
  | ["temporalDateInstantBrand"] => do
    guard (headerOK header)
    let .ok ts := DateInstantBrand.lexAll body | none
    let p ← DateInstantBrand.parse ts
    guard (DateInstantBrand.check p)
    return kind
  | ["temporalDateInstant"] => do
    guard (headerOK header)
    let .ok ts := DateInstant.lexAll body | none
    let p ← DateInstant.parse ts
    guard (DateInstant.check p)
    return kind
  | ["dateHint"] => do
    guard (headerOK header)
    let .ok ts := DateHint.lexAll body | none
    let p ← DateHint.parse ts
    guard (DateHint.check p)
    return kind
  | ["dateHintReject"] => do
    guard (headerOK header)
    let .ok ts := DateHintReject.lexAll body | none
    let p ← DateHintReject.parse ts
    guard (DateHintReject.check p)
    return kind
  | ["dateUnbound"] => do
    guard (headerOK header)
    let .ok ts := DateUnbound.lexAll body | none
    let p ← DateUnbound.parse ts
    guard (DateUnbound.check p)
    return kind
  | ["dateJSONAbrupt"] => do
    guard (headerOK header)
    let .ok ts := DateJSONAbrupt.lexAll body | none
    let p ← DateJSONAbrupt.parse ts
    guard (DateJSONAbrupt.check p)
    return kind
  | ["dateJSONTrack"] => do
    guard (headerOK header)
    let .ok ts := DateJSONTrack.lexAll body | none
    let p ← DateJSONTrack.parse ts
    guard (DateJSONTrack.check p)
    return kind
  | ["dateJSONBox"] => do
    guard (headerOK header)
    let .ok ts := DateJSONBox.lexAll body | none
    let p ← DateJSONBox.parse ts
    guard (DateJSONBox.check p)
    return kind
  | ["dateISO"] => do
    guard (headerOK header)
    let .ok ts := DateISO.lexAll body | none
    let p ← DateISO.parse ts
    guard (DateISO.check p)
    return kind
  | ["dateNoSlot"] => do
    guard (headerOK header)
    let .ok ts := DateNoSlot.lexAll body | none
    let p ← DateNoSlot.parse ts
    guard (DateNoSlot.check p)
    return kind
  | ["dateTimeClipValue"] => do
    guard (headerOK header)
    let .ok ts := DateTimeClipValue.lexAll body | none
    let p ← DateTimeClipValue.parse ts
    guard (DateTimeClipValue.check p)
    return kind
  | ["dateLocalISO"] => do
    guard (headerOK header)
    let .ok ts := DateLocalISO.lexAll body | none
    let p ← DateLocalISO.parse ts
    guard (DateLocalISO.check p)
    return kind
  | ["dateJSONResult"] => do
    guard (headerOK header)
    let .ok ts := DateJSONResult.lexAll body | none
    let p ← DateJSONResult.parse ts
    guard (DateJSONResult.check p)
    return kind
  | ["dateDisplayInvalid"] => do
    guard (headerOK header)
    let .ok ts := DateDisplayInvalid.lexAll body | none
    let p ← DateDisplayInvalid.parse ts
    guard (DateDisplayInvalid.check p)
    return kind
  | ["dateEnglish"] => do
    guard (headerOK header)
    let .ok ts := DateEnglish.lexAll body | none
    let p ← DateEnglish.parse ts
    guard (DateEnglish.check p)
    return kind
  | ["dateDisplayYear"] => do
    guard (headerOK header)
    let .ok ts := DateDisplayYear.lexAll body | none
    let p ← DateDisplayYear.parse ts
    guard (DateDisplayYear.check p)
    return kind
  | ["dateDisplayYearZone"] => do
    guard (headerOK header)
    let .ok ts := DateDisplayYearZone.lexAll body | none
    let p ← DateDisplayYearZone.parse ts
    guard (DateDisplayYearZone.check p)
    return kind
  | ["dateParseLimit"] => do
    guard (headerOK header)
    let .ok ts := DateParseLimit.lexAll body | none
    let p ← DateParseLimit.parse ts
    guard (DateParseLimit.check p)
    return kind
  | ["dateReduced"] => do
    guard (headerOK header)
    let .ok ts := DateReduced.lexAll body | none
    let p ← DateReduced.parse ts
    guard (DateReduced.check p)
    return kind
  | ["proxyForward"] => do
    guard (headerOK header)
    let .ok ts := ProxyForward.lexAll body | none
    let xs ← ProxyForward.parse ts
    guard (ProxyForward.verify xs)
    return kind
  | ["dateCoercion"] => do
    guard (headerOK header)
    let .ok ts := DateCoercion.lexAll body | none
    let p ← DateCoercion.parse ts
    guard (DateCoercion.check p)
    return kind
  | ["proxyDelegate"] => do
    guard (headerOK header)
    let .ok ts := ProxyDelegate.lexAll body | none
    let xs ← ProxyDelegate.parse ts
    guard (ProxyDelegate.verify false xs)
    return kind
  | ["proxyDelegateArray"] => do
    guard (headerOK header)
    let .ok ts := ProxyDelegate.lexAll body | none
    let xs ← ProxyDelegate.parse ts
    guard (ProxyDelegate.verify true xs)
    return kind
  | ["dateArgumentThrow"] => do
    guard (headerOK header)
    let .ok ts := DateArgumentThrow.lexAll body | none
    let p ← DateArgumentThrow.parse ts
    guard (DateArgumentThrow.check p)
    return kind
  | ["dateArgumentLog"] => do
    guard (headerOK header)
    let .ok ts := DateArgumentLog.lexAll body | none
    let p ← DateArgumentLog.parse ts
    guard (DateArgumentLog.check p)
    return kind
  | ["proxyQuery"] => do
    guard (headerOK header)
    let .ok ts := ProxyQuery.lexAll body | none
    let xs ← ProxyQuery.parse ts
    guard (ProxyQuery.verify false xs)
    return kind
  | ["proxyQueryArray"] => do
    guard (headerOK header)
    let .ok ts := ProxyQuery.lexAll body | none
    let xs ← ProxyQuery.parse ts
    guard (ProxyQuery.verify true xs)
    return kind
  | ["dateArgumentObject"] => do
    guard (headerOK header)
    let .ok ts := DateArgumentObject.lexAll body | none
    let p ← DateArgumentObject.parse ts
    guard (DateArgumentObject.check p)
    return kind
  | ["dateArgumentBypass"] => do
    guard (headerOK header)
    let .ok ts := DateArgumentBypass.lexAll body | none
    let p ← DateArgumentBypass.parse ts
    guard (DateArgumentBypass.check p)
    return kind
  | ["dateCallType"] => do
    guard (headerOK header)
    let .ok ts := DateCallType.lexAll body | none
    let p ← DateCallType.parse ts
    guard (DateCallType.check p)
    return kind
  | ["dateSubclass"] => do
    guard (headerOK header)
    let .ok ts := DateSubclass.lexAll body | none
    let p ← DateSubclass.parse ts
    guard (DateSubclass.check p)
    return kind
  | ["proxyUpdate"] => do
    guard (headerOK header)
    let .ok ts := ProxyUpdate.lexAll body | none
    let xs ← ProxyUpdate.parse ts
    guard (ProxyUpdate.verify false xs)
    return kind
  | ["proxyUpdateArray"] => do
    guard (headerOK header)
    let .ok ts := ProxyUpdate.lexAll body | none
    let xs ← ProxyUpdate.parse ts
    guard (ProxyUpdate.verify true xs)
    return kind
  | ["datePattern"] => do
    guard (headerOK header)
    let .ok ts := DatePattern.lexAll body | none
    let p ← DatePattern.parse ts
    guard (DatePattern.check p)
    return kind
  | ["proxyRemove"] => do
    guard (headerOK header)
    let .ok ts := ProxyRemove.lexAll body | none
    let xs ← ProxyRemove.parse ts
    guard (ProxyRemove.both xs)
    return kind
  | ["proxyRemoveSloppy"] => do
    guard (headerOK header)
    let .ok ts := ProxyRemove.lexAll body | none
    let xs ← ProxyRemove.parse ts
    guard (ProxyRemove.verify false xs)
    return kind
  | ["proxyRemoveStrict"] => do
    guard (headerOK header)
    let .ok ts := ProxyRemove.lexAll body | none
    let xs ← ProxyRemove.parse ts
    guard (ProxyRemove.verify true xs)
    return kind
  | ["datePatternZone"] => do
    guard (headerOK header)
    let .ok ts := DatePatternZone.lexAll body | none
    let p ← DatePatternZone.parse ts
    guard (DatePatternZone.check p)
    return kind
  | ["proxyInspect"] => do
    guard (headerOK header)
    let .ok ts := ProxyInspect.lexAll body | none
    let xs ← ProxyInspect.parse ts
    guard (ProxyInspect.verify .bare xs)
    return kind
  | ["proxyInspectHelper"] => do
    guard (headerOK header)
    let .ok ts := ProxyInspect.lexAll body | none
    let xs ← ProxyInspect.parse ts
    guard (ProxyInspect.verify .helpers xs)
    return kind
  | ["proxyInspectArray"] => do
    guard (headerOK header)
    let .ok ts := ProxyInspect.lexAll body | none
    let xs ← ProxyInspect.parse ts
    guard (ProxyInspect.verify .compare xs)
    return kind
  | ["dateYearZero"] => do
    guard (headerOK header)
    let .ok ts := DateYearZero.lexAll body | none
    let p ← DateYearZero.parse ts
    guard (DateYearZero.check p)
    return kind
  | ["proxyNames"] => do
    guard (headerOK header)
    let .ok ts := ProxyNames.lexAll body | none
    let xs ← ProxyNames.parse ts
    guard (ProxyNames.verify false xs)
    return kind
  | ["proxyNamesArray"] => do
    guard (headerOK header)
    let .ok ts := ProxyNames.lexAll body | none
    let xs ← ProxyNames.parse ts
    guard (ProxyNames.verify true xs)
    return kind
  | ["dateRoundTrip"] => do
    guard (headerOK header)
    let .ok ts := DateRoundTrip.lexAll body | none
    let p ← DateRoundTrip.parse ts
    guard (DateRoundTrip.check p)
    return kind
  | ["proxyRevoke"] => do
    guard (headerOK header)
    let .ok ts := ProxyRevoke.lexAll body | none
    let xs ← ProxyRevoke.parse ts
    guard (ProxyRevoke.verify xs)
    return kind
  | ["stringPatternSearch"] => do
    guard (headerOK header)
    let .ok ts := StringPatternSearch.lexAll body | none
    let p ← StringPatternSearch.parse ts
    guard (StringPatternSearch.check p)
    return kind
  | ["stringPatternMatch"] => do
    guard (headerOK header)
    let .ok ts := StringPatternMatch.lexAll body | none
    let p ← StringPatternMatch.parse ts
    guard (StringPatternMatch.check p)
    return kind
  | ["stringPatternCursor"] => do
    guard (headerOK header)
    let .ok ts := StringPatternCursor.lexAll body | none
    let p ← StringPatternCursor.parse ts
    guard (StringPatternCursor.check p)
    return kind
  | ["stringPatternObject"] => do
    guard (headerOK header)
    let .ok ts := StringPatternObject.lexAll body | none
    let p ← StringPatternObject.parse ts
    guard (StringPatternObject.check p)
    return kind
  | ["stringPatternBorrow"] => do
    guard (headerOK header)
    let .ok ts := StringPatternBorrow.lexAll body | none
    let p ← StringPatternBorrow.parse ts
    guard (StringPatternBorrow.check p)
    return kind
  | ["stringPatternTemplate"] => do
    guard (headerOK header)
    let .ok ts := StringPatternTemplate.lexAll body | none
    let p ← StringPatternTemplate.parse ts
    guard (StringPatternTemplate.check p)
    return kind
  | ["stringPatternCallback"] => do
    guard (headerOK header)
    let .ok ts := StringPatternCallback.lexAll body | none
    let p ← StringPatternCallback.parse ts
    guard (StringPatternCallback.check p)
    return kind
  | ["stringPatternOrder"] => do
    guard (headerOK header)
    let .ok ts := StringPatternOrder.lexAll body | none
    let p ← StringPatternOrder.parse ts
    guard (StringPatternOrder.check p)
    return kind
  | ["stringCodes"] => do
    guard (headerOK header)
    let .ok ts := StringCodes.lexAll body | none
    let p ← StringCodes.parse ts
    guard (StringCodes.check p)
    return kind
  | ["stringCodeUnits"] => do
    guard (headerOK header)
    let .ok ts := StringCodeUnits.lexAll body | none
    let p ← StringCodeUnits.parse ts
    guard (StringCodeUnits.check p)
    return kind
  | ["stringCodeAlias"] => do
    guard (headerOK header)
    let .ok ts := StringCodeAlias.lexAll body | none
    let p ← StringCodeAlias.parse ts
    guard (StringCodeAlias.check p)
    return kind
  | ["stringCodeGetter"] => do
    guard (headerOK header)
    let .ok ts := StringCodeGetter.lexAll body | none
    let p ← StringCodeGetter.parse ts
    guard (StringCodeGetter.check p)
    return kind
  | ["stringCodeZero"] => do
    guard (headerOK header)
    let .ok ts := StringCodeZero.lexAll body | none
    let p ← StringCodeZero.parse ts
    guard (StringCodeZero.check p)
    return kind
  | ["stringCodeHooks"] => do
    guard (headerOK header)
    let .ok ts := StringCodeHooks.lexAll body | none
    let p ← StringCodeHooks.parse ts
    guard (StringCodeHooks.check p)
    return kind
  | ["stringRaw"] => do
    guard (headerOK header)
    let .ok ts := StringRaw.lexAll body | none
    let p ← StringRaw.parse ts
    guard (StringRaw.check p)
    return kind
  | ["stringRawGetter"] => do
    guard (headerOK header)
    let .ok ts := StringRawGetter.lexAll body | none
    let p ← StringRawGetter.parse ts
    guard (StringRawGetter.check p)
    return kind
  | ["stringRawTag"] => do
    guard (headerOK header)
    let .ok ts := StringRawTag.lexAll body | none
    let p ← StringRawTag.parse ts
    guard (StringRawTag.check p)
    return kind
  | ["stringPatternPair"] => do
    guard (headerOK header)
    let .ok ts := StringPatternPair.lexAll body | none
    let p ← StringPatternPair.parse ts
    guard (StringPatternPair.check p)
    return kind
  | ["stringPatternDirect"] => do
    guard (headerOK header)
    let .ok ts := StringPatternDirect.lexAll body | none
    let p ← StringPatternDirect.parse ts
    guard (StringPatternDirect.check p)
    return kind
  | ["stringReplacePlain"] => do
    guard (headerOK header)
    let .ok ts := StringReplacePlain.lexAll body | none
    let p ← StringReplacePlain.parse ts
    guard (StringReplacePlain.check p)
    return kind
  | ["stringReplaceConstruct"] => do
    guard (headerOK header)
    let .ok ts := StringReplaceConstruct.lexAll body | none
    let p ← StringReplaceConstruct.parse ts
    guard (StringReplaceConstruct.check p)
    return kind
  | ["stringReplaceGlobal"] => do
    guard (headerOK header)
    let .ok ts := StringReplaceGlobal.lexAll body | none
    let p ← StringReplaceGlobal.parse ts
    guard (StringReplaceGlobal.check p)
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
