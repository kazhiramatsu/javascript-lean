import Test262DescriptorDiagnostic
import Test262FunctionProtoFields
import Test262FunctionBuiltinLength
import Test262FunctionScriptLength
import Test262FunctionNameEdits
import Test262FunctionStaticName
import Test262FunctionComputedName
import Test262ArgumentLoopEdit
import Test262ArgumentParamShadow
import Test262ArgumentOwnAttributes
import Test262ArgumentIsolation
import Test262ArgumentIteratorFrames
import Test262ArgumentCallee
import Test262ArgumentPoisonMetadata
import Test262FunctionSpreadPrimitive
import Test262FunctionFinallyReturn
import Test262FunctionRestNames
import Test262FunctionHeritage
import Test262FunctionLiteralClosure
import Test262FunctionQueuedSearch
import Test262FunctionMembership
import Test262FunctionMembershipLoops
import Test262FunctionProxyMetadata
import Test262FunctionBoundFactory
import Test262FunctionBodyConversion
import Test262FunctionAnonymousBinding
import Test262FunctionEvalWithParam
import Test262FunctionParameterCuts
import Test262FunctionCapturedThis
import Test262FunctionStrictCaller
import Test262FunctionEvalDeclaration
import Test262ArgumentLengthView
import Test262FunctionCallVectors
import Test262FunctionApplyVectors
import Test262FunctionNameFor
import Test262FunctionNameBinding
import Test262FunctionNameAssignment
import Test262FunctionNameProperty
import Test262FunctionNameMethod
import Test262FunctionBuiltinPrototype
import Test262FunctionBuiltinConstruct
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
import Test262GlobalLockedShadow
import Test262ArgumentBagTag
import Test262GlobalBagFailure
import Test262ErrorReceiverBag
import Test262ErrorCreateCopy
import Test262DocumentFormHook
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
  | ["functionProtoFields"] => do
    guard (headerOK header)
    let .ok ts := FunctionProtoFields.lexAll body | none
    let p ← FunctionProtoFields.parse ts
    guard (FunctionProtoFields.check p)
    return kind
  | ["functionBuiltinLength"] => do
    guard (headerOK header)
    let .ok ts := FunctionBuiltinLength.lexAll body | none
    let p ← FunctionBuiltinLength.parse ts
    guard (FunctionBuiltinLength.check p)
    return kind
  | ["functionScriptLength"] => do
    guard (headerOK header)
    let .ok ts := FunctionScriptLength.lexAll body | none
    let p ← FunctionScriptLength.parse ts
    guard (FunctionScriptLength.check p)
    return kind
  | ["functionNameEdits"] => do
    guard (headerOK header)
    let .ok ts := FunctionNameEdits.lexAll body | none
    let p ← FunctionNameEdits.parse ts
    guard (FunctionNameEdits.check p)
    return kind
  | ["functionStaticName"] => do
    guard (headerOK header)
    let .ok ts := FunctionStaticName.lexAll body | none
    let p ← FunctionStaticName.parse ts
    guard (FunctionStaticName.check p)
    return kind
  | ["functionComputedName"] => do
    guard (headerOK header)
    let .ok ts := FunctionComputedName.lexAll body | none
    let p ← FunctionComputedName.parse ts
    guard (FunctionComputedName.check p)
    return kind
  | ["argumentLoopEdit"] => do
    guard (headerOK header)
    let .ok ts := ArgumentLoopEdit.lexAll body | none
    let p ← ArgumentLoopEdit.parse ts
    guard (ArgumentLoopEdit.check p)
    return kind
  | ["argumentParamShadow"] => do
    guard (headerOK header)
    let .ok ts := ArgumentParamShadow.lexAll body | none
    let p ← ArgumentParamShadow.parse ts
    guard (ArgumentParamShadow.check p)
    return kind
  | ["argumentOwnAttributes"] => do
    guard (headerOK header)
    let .ok ts := ArgumentOwnAttributes.lexAll body | none
    let p ← ArgumentOwnAttributes.parse ts
    guard (ArgumentOwnAttributes.check p)
    return kind
  | ["argumentIsolation"] => do
    guard (headerOK header)
    let .ok ts := ArgumentIsolation.lexAll body | none
    let p ← ArgumentIsolation.parse ts
    guard (ArgumentIsolation.check p)
    return kind
  | ["argumentIteratorFrames"] => do
    guard (headerOK header)
    let .ok ts := ArgumentIteratorFrames.lexAll body | none
    let p ← ArgumentIteratorFrames.parse ts
    guard (ArgumentIteratorFrames.check p)
    return kind
  | ["argumentCallee"] => do
    guard (headerOK header)
    let .ok ts := ArgumentCallee.lexAll body | none
    let p ← ArgumentCallee.parse ts
    guard (ArgumentCallee.check p)
    return kind
  | ["argumentPoisonMetadata"] => do
    guard (headerOK header)
    let .ok ts := ArgumentPoisonMetadata.lexAll body | none
    let p ← ArgumentPoisonMetadata.parse ts
    guard (ArgumentPoisonMetadata.check p)
    return kind
  | ["functionSpreadPrimitive"] => do
    guard (headerOK header)
    let .ok ts := FunctionSpreadPrimitive.lexAll body | none
    let p ← FunctionSpreadPrimitive.parse ts
    guard (FunctionSpreadPrimitive.check p)
    return kind
  | ["functionFinallyReturn"] => do
    guard (headerOK header)
    let .ok ts := FunctionFinallyReturn.lexAll body | none
    let p ← FunctionFinallyReturn.parse ts
    guard (FunctionFinallyReturn.check p)
    return kind
  | ["functionRestNames"] => do
    guard (headerOK header)
    let .ok ts := FunctionRestNames.lexAll body | none
    let p ← FunctionRestNames.parse ts
    guard (FunctionRestNames.check p)
    return kind
  | ["functionHeritage"] => do
    guard (headerOK header)
    let .ok ts := FunctionHeritage.lexAll body | none
    let p ← FunctionHeritage.parse ts
    guard (FunctionHeritage.check p)
    return kind
  | ["functionLiteralClosure"] => do
    guard (headerOK header)
    let .ok ts := FunctionLiteralClosure.lexAll body | none
    let p ← FunctionLiteralClosure.parse ts
    guard (FunctionLiteralClosure.check p)
    return kind
  | ["functionQueuedSearch"] => do
    guard (headerOK header)
    let .ok ts := FunctionQueuedSearch.lexAll body | none
    let p ← FunctionQueuedSearch.parse ts
    guard (FunctionQueuedSearch.check p)
    return kind
  | ["functionMembership"] => do
    guard (headerOK header)
    let .ok ts := FunctionMembership.lexAll body | none
    let p ← FunctionMembership.parse ts
    guard (FunctionMembership.check p)
    return kind
  | ["functionMembershipLoops"] => do
    guard (headerOK header)
    let .ok ts := FunctionMembershipLoops.lexAll body | none
    let p ← FunctionMembershipLoops.parse ts
    guard (FunctionMembershipLoops.check p)
    return kind
  | ["functionProxyMetadata"] => do
    guard (headerOK header)
    let .ok ts := FunctionProxyMetadata.lexAll body | none
    let p ← FunctionProxyMetadata.parse ts
    guard (FunctionProxyMetadata.check p)
    return kind
  | ["functionBoundFactory"] => do
    guard (headerOK header)
    let .ok ts := FunctionBoundFactory.lexAll body | none
    let p ← FunctionBoundFactory.parse ts
    guard (FunctionBoundFactory.check p)
    return kind
  | ["functionBodyConversion"] => do
    guard (headerOK header)
    let .ok ts := FunctionBodyConversion.lexAll body | none
    let p ← FunctionBodyConversion.parse ts
    guard (FunctionBodyConversion.check p)
    return kind
  | ["functionAnonymousBinding"] => do
    guard (headerOK header)
    let .ok ts := FunctionAnonymousBinding.lexAll body | none
    let p ← FunctionAnonymousBinding.parse ts
    guard (FunctionAnonymousBinding.check p)
    return kind
  | ["functionEvalWithParam"] => do
    guard (headerOK header)
    let .ok ts := FunctionEvalWithParam.lexAll body | none
    let p ← FunctionEvalWithParam.parse ts
    guard (FunctionEvalWithParam.check p)
    return kind
  | ["functionParameterCuts"] => do
    guard (headerOK header)
    let .ok ts := FunctionParameterCuts.lexAll body | none
    let p ← FunctionParameterCuts.parse ts
    guard (FunctionParameterCuts.check p)
    return kind
  | ["functionCapturedThis"] => do
    guard (headerOK header)
    let .ok ts := FunctionCapturedThis.lexAll body | none
    let p ← FunctionCapturedThis.parse ts
    guard (FunctionCapturedThis.check p)
    return kind
  | ["functionStrictCaller"] => do
    guard (headerOK header)
    let .ok ts := FunctionStrictCaller.lexAll body | none
    let p ← FunctionStrictCaller.parse ts
    guard (FunctionStrictCaller.check p)
    return kind
  | ["functionEvalDeclaration"] => do
    guard (headerOK header)
    let .ok ts := FunctionEvalDeclaration.lexAll body | none
    let p ← FunctionEvalDeclaration.parse ts
    guard (FunctionEvalDeclaration.check p)
    return kind
  | ["argumentLengthView"] => do
    guard (headerOK header)
    let .ok ts := ArgumentLengthView.lexAll body | none
    let p ← ArgumentLengthView.parse ts
    guard (ArgumentLengthView.check p)
    return kind
  | ["functionCallVectors"] => do
    guard (headerOK header)
    let .ok ts := FunctionCallVectors.lexAll body | none
    let p ← FunctionCallVectors.parse ts
    guard (FunctionCallVectors.check p)
    return kind
  | ["functionApplyVectors"] => do
    guard (headerOK header)
    let .ok ts := FunctionApplyVectors.lexAll body | none
    let p ← FunctionApplyVectors.parse ts
    guard (FunctionApplyVectors.check p)
    return kind
  | ["functionNameFor"] => do
    guard (headerOK header)
    let .ok ts := FunctionNameFor.lexAll body | none
    let p ← FunctionNameFor.parse ts
    guard (FunctionNameFor.check p)
    return kind
  | ["functionNameBinding"] => do
    guard (headerOK header)
    let .ok ts := FunctionNameBinding.lexAll body | none
    let p ← FunctionNameBinding.parse ts
    guard (FunctionNameBinding.check p)
    return kind
  | ["functionNameAssignment"] => do
    guard (headerOK header)
    let .ok ts := FunctionNameAssignment.lexAll body | none
    let p ← FunctionNameAssignment.parse ts
    guard (FunctionNameAssignment.check p)
    return kind
  | ["functionNameProperty"] => do
    guard (headerOK header)
    let .ok ts := FunctionNameProperty.lexAll body | none
    let p ← FunctionNameProperty.parse ts
    guard (FunctionNameProperty.check p)
    return kind
  | ["functionNameMethod"] => do
    guard (headerOK header)
    let .ok ts := FunctionNameMethod.lexAll body | none
    let p ← FunctionNameMethod.parse ts
    guard (FunctionNameMethod.check p)
    return kind
  | ["functionBuiltinPrototype"] => do
    guard (headerOK header)
    let .ok ts := FunctionBuiltinPrototype.lexAll body | none
    let p ← FunctionBuiltinPrototype.parse ts
    guard (FunctionBuiltinPrototype.check p)
    return kind
  | ["functionBuiltinConstruct"] => do
    guard (headerOK header)
    let .ok ts := FunctionBuiltinConstruct.lexAll body | none
    let p ← FunctionBuiltinConstruct.parse ts
    guard (FunctionBuiltinConstruct.check p)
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
  | ["globalLockedShadow"] => do
    guard (headerOK header)
    let .ok ts := GlobalLockedShadow.lexAll body | none
    let p ← GlobalLockedShadow.parse ts
    guard (GlobalLockedShadow.check p)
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
