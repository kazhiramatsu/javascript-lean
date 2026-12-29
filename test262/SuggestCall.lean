import Test262CallMember
import Test262CallInvalid
import Test262NewCapture
import Test262CallActual
import Test262CallOrder
import Test262EvalArguments
import Test262EvalInherited
import Test262EvalForeign
import Test262CallCapture
import Test262CallBase
import Test262ReferencePrimitive
import Test262ReferenceMissing
import Test262ReferenceDelete
import Test262ReferenceUpdate
import Test262ReferenceVoid
import Test262ReferenceFields
import Test262ReferenceLineage
import Test262ReferenceCounter
import Test262ReferenceAliases
import Test262AccessorBuiltin
import Test262AccessorCatalogue
import Test262ObjectAttributes
import Test262OperatorTypeof
import Test262EvalSpacing
import Test262StringUnits
import Test262StringLegacy
import Test262StringLineEval
import Test262StringPair
import Test262EqualityHook
import Test262EqualityIdentity
import Test262EqualityThrow
import Test262EqualityEval
import Test262ListActuals
import Test262NumberGlobals
import Test262GradualUnderflow
import Test262AnnexBarrier
import Test262AnnexScript
import Test262AnnexParameter
import Test262AnnexCapture
import Test262AnnexGlobal
import Test262AnnexLocalContrast
import Test262ThisForward
import Test262ThisNest
import Test262ThisAccessor
import Test262ThisCreated
import Test262ThisDynamic
import Test262ThisReplace
import Test262CallActivation
import Test262ActivationScope
import Test262AtomicAccess
import Test262AtomicCell
import Test262AtomicReject
import Test262AtomicRevalidate
import Test262AtomicPermit
import Test262AtomicWaitGate
import Test262BufferMove
import Test262BufferSpecies
import Test262BufferSlice
import Test262BufferView
import Test262BufferBuild
import Test262BufferTarget
import Test262BufferIndex
import Test262Uint8Hex
import Test262Uint8Guard
import Test262Uint8Brand
import Test262BufferMeta
import Test262BufferSlots
import Test262BufferBoundary
import Test262BufferAttempt
import Test262AtomicWaitReceiver
import Test262AtomicCaptured
import Test262AtomicImmediate
import Test262AtomicNotify
import Test262AtomicViews
import Test262AtomicStoreViews
import Test262AtomicLockFree
import Test262AtomicPause
import Test262AtomicRetry
import Test262AtomicAgent
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def callMemberCandidate (body : String) : Bool :=
  match CallMember.lex body with
  | .error _ => false
  | .ok ts =>
    match CallMember.parse ts with
    | some p => CallMember.check p
    | none => false

private def callMemberSloppyCandidate (body : String) : Bool :=
  match CallMember.lex body with
  | .error _ => false
  | .ok ts =>
    match CallMember.parse ts with
    | some p => CallMember.succeeds false p
    | none => false

private def callInvalidCandidate (body : String) : Bool :=
  match CallInvalid.lex body with
  | .error _ => false
  | .ok ts =>
    match CallInvalid.parse ts with
    | some p => CallInvalid.check p
    | none => false

private def newCaptureCandidate (body : String) : Bool :=
  match NewCapture.lex body with
  | .error _ => false
  | .ok ts =>
    match NewCapture.parse ts with
    | some p => NewCapture.check false p
    | none => false

private def newCaptureRealmCandidate (body : String) : Bool :=
  match NewCapture.lex body with
  | .error _ => false
  | .ok ts =>
    match NewCapture.parse ts with
    | some p => NewCapture.check true p
    | none => false

private def callActualCandidate (body : String) : Bool :=
  match CallActual.lex body with
  | .error _ => false
  | .ok ts =>
    match CallActual.parse ts with
    | some p => CallActual.check p
    | none => false

private def callOrderCandidate (body : String) : Bool :=
  match CallOrder.lex body with
  | .error _ => false
  | .ok ts =>
    match CallOrder.parse ts with
    | some p => CallOrder.check p
    | none => false

private def callOrderSloppyCandidate (body : String) : Bool :=
  match CallOrder.lex body with
  | .error _ => false
  | .ok ts =>
    match CallOrder.parse ts with
    | some p => CallOrder.succeeds false p
    | none => false

private def evalArgumentsCandidate (body : String) : Bool :=
  match EvalArguments.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalArguments.parse ts with
    | some p => EvalArguments.check p
    | none => false

private def evalInheritedStrictCandidate (body : String) : Bool :=
  match EvalInherited.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalInherited.parse ts with
    | some p => EvalInherited.succeeds true p
    | none => false

private def evalInheritedSloppyCandidate (body : String) : Bool :=
  match EvalInherited.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalInherited.parse ts with
    | some p => EvalInherited.succeeds false p
    | none => false

private def evalForeignSloppyCandidate (body : String) : Bool :=
  match EvalForeign.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalForeign.parse ts with
    | some p => EvalForeign.check p
    | none => false

private def callCaptureCandidate (body : String) : Bool :=
  match CallCapture.lex body with
  | .error _ => false
  | .ok ts =>
    match CallCapture.parse ts with
    | some p => CallCapture.check p
    | none => false

private def callBaseSloppyCandidate (body : String) : Bool :=
  match CallBase.lex body with
  | .error _ => false
  | .ok ts =>
    match CallBase.parse ts with
    | some p => CallBase.check p
    | none => false

private def referencePrimitiveCandidate (body : String) : Bool :=
  match ReferencePrimitive.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferencePrimitive.parse ts with
    | some p => ReferencePrimitive.check false p
    | none => false

private def referencePrimitiveRealmCandidate (body : String) : Bool :=
  match ReferencePrimitive.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferencePrimitive.parse ts with
    | some p => ReferencePrimitive.check true p
    | none => false

private def referenceMissingCandidate (body : String) : Bool :=
  match ReferenceMissing.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferenceMissing.parse ts with
    | some p => ReferenceMissing.check p
    | none => false

private def referenceMissingStrictCandidate (body : String) : Bool :=
  match ReferenceMissing.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferenceMissing.parse ts with
    | some p => ReferenceMissing.strictCheck p
    | none => false

private def referenceDeleteCandidate (body : String) : Bool :=
  match ReferenceDelete.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferenceDelete.parse ts with
    | some p => ReferenceDelete.check p
    | none => false

private def referenceDeleteSloppyCandidate (body : String) : Bool :=
  match ReferenceDelete.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferenceDelete.parse ts with
    | some p => ReferenceDelete.single p
    | none => false

private def referenceUpdateCandidate (body : String) : Bool :=
  match ReferenceUpdate.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferenceUpdate.parse ts with
    | some p => ReferenceUpdate.check p
    | none => false

private def referenceVoidCandidate (body : String) : Bool :=
  match ReferenceVoid.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferenceVoid.parse ts with
    | some p => ReferenceVoid.check p
    | none => false

private def referenceVoidSloppyCandidate (body : String) : Bool :=
  match ReferenceVoid.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferenceVoid.parse ts with
    | some p => ReferenceVoid.singleCheck p
    | none => false

private def referenceFieldsCandidate (body : String) : Bool :=
  match ReferenceFields.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferenceFields.parse ts with
    | some p => ReferenceFields.check p
    | none => false

private def referenceLineageCandidate (body : String) : Bool :=
  match ReferenceLineage.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferenceLineage.parse ts with
    | some p => ReferenceLineage.check p
    | none => false

private def referenceCounterCandidate (body : String) : Bool :=
  match ReferenceCounter.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferenceCounter.parse ts with
    | some p => ReferenceCounter.check p
    | none => false

private def referenceAliasesCandidate (body : String) : Bool :=
  match ReferenceAliases.lex body with
  | .error _ => false
  | .ok ts =>
    match ReferenceAliases.parse ts with
    | some p => ReferenceAliases.check p
    | none => false

private def accessorBuiltinCandidate (body : String) : Bool :=
  match AccessorBuiltin.lex body with
  | .error _ => false
  | .ok ts =>
    match AccessorBuiltin.parse ts with
    | some p => AccessorBuiltin.check p
    | none => false

private def accessorCatalogueCandidate (body : String) : Bool :=
  match AccessorCatalogue.lex body with
  | .error _ => false
  | .ok ts =>
    match AccessorCatalogue.parse ts with
    | some p => AccessorCatalogue.check p
    | none => false

private def objectAttributesCandidate (body : String) : Bool :=
  match ObjectAttributes.lex body with
  | .error _ => false
  | .ok ts =>
    match ObjectAttributes.parse ts with
    | some p => ObjectAttributes.check p
    | none => false

private def objectAttributesSloppyCandidate (body : String) : Bool :=
  match ObjectAttributes.lex body with
  | .error _ => false
  | .ok ts =>
    match ObjectAttributes.parse ts with
    | some p => ObjectAttributes.single p
    | none => false

private def operatorTypeofCandidate (body : String) : Bool :=
  match OperatorTypeof.lex body with
  | .error _ => false
  | .ok ts =>
    match OperatorTypeof.parse ts with
    | some p => OperatorTypeof.check false p
    | none => false

private def operatorTypeofFunctionCandidate (body : String) : Bool :=
  match OperatorTypeof.lex body with
  | .error _ => false
  | .ok ts =>
    match OperatorTypeof.parse ts with
    | some p => OperatorTypeof.check true p
    | none => false

private def evalSpacingCandidate (body : String) : Bool :=
  match EvalSpacing.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalSpacing.parse ts with
    | some p => EvalSpacing.check p
    | none => false

private def stringUnitsCandidate (body : String) : Bool :=
  match StringUnits.lex body with
  | .error _ => false
  | .ok ts =>
    match StringUnits.parse ts with
    | some p => StringUnits.check p
    | none => false

private def stringLegacySloppyCandidate (body : String) : Bool :=
  StringLegacy.candidate (body.splitOn "\n")

private def stringLineEvalCandidate (body : String) : Bool :=
  match StringLineEval.lex body with
  | .error _ => false
  | .ok ts =>
    match StringLineEval.parse ts with
    | some p => StringLineEval.check p
    | none => false

private def stringPairCandidate (body : String) : Bool :=
  match StringPair.lex body with
  | .error _ => false
  | .ok ts =>
    match StringPair.parse ts with
    | some p => StringPair.check p
    | none => false

private def equalityHookCandidate (body : String) : Bool :=
  match EqualityHook.lex body with
  | .error _ => false
  | .ok ts =>
    match EqualityHook.parse ts with
    | some p => EqualityHook.check p
    | none => false

private def equalityIdentityCandidate (body : String) : Bool :=
  match EqualityIdentity.lex body with
  | .error _ => false
  | .ok ts =>
    match EqualityIdentity.parse ts with
    | some p => EqualityIdentity.check p
    | none => false

private def equalityThrowCandidate (body : String) : Bool :=
  match EqualityThrow.lex body with
  | .error _ => false
  | .ok ts =>
    match EqualityThrow.parse ts with
    | some p => EqualityThrow.check p
    | none => false

private def equalityEvalCandidate (body : String) : Bool :=
  match EqualityEval.lex body with
  | .error _ => false
  | .ok ts =>
    match EqualityEval.parse ts with
    | some p => EqualityEval.check p
    | none => false

private def listActualsCandidate (body : String) : Bool :=
  match ListActuals.lex body with
  | .error _ => false
  | .ok ts =>
    match ListActuals.parse ts with
    | some p => ListActuals.check p
    | none => false

private def numberGlobalsCandidate (body : String) : Bool :=
  match NumberGlobals.lex body with
  | .error _ => false
  | .ok ts =>
    match NumberGlobals.parse ts with
    | some p => NumberGlobals.check p
    | none => false

private def numberGlobalsSloppyCandidate (body : String) : Bool :=
  match NumberGlobals.lex body with
  | .error _ => false
  | .ok ts =>
    match NumberGlobals.parse ts with
    | some p => NumberGlobals.single p
    | none => false

private def gradualUnderflowCandidate (body : String) : Bool :=
  match GradualUnderflow.lex body with
  | .error _ => false
  | .ok ts =>
    match GradualUnderflow.parse ts with
    | some p => GradualUnderflow.check p
    | none => false

private def annexBarrierCandidate (body : String) : Bool :=
  match AnnexBarrier.lex body with
  | .error _ => false
  | .ok ts =>
    match AnnexBarrier.parse ts with
    | some p => AnnexBarrier.check p
    | none => false

private def annexScriptCandidate (body : String) : Bool :=
  match AnnexScript.lex body with
  | .error _ => false
  | .ok ts =>
    match AnnexScript.parse ts with
    | some p => AnnexScript.checkKind false p
    | none => false

private def annexParameterCandidate (body : String) : Bool :=
  match AnnexParameter.lex body with
  | .error _ => false
  | .ok ts =>
    match AnnexParameter.parse ts with
    | some p => AnnexParameter.check p
    | none => false

private def annexCaptureCandidate (body : String) : Bool :=
  match AnnexCapture.lex body with
  | .error _ => false
  | .ok ts =>
    match AnnexCapture.parse ts with
    | some p => AnnexCapture.check p
    | none => false

private def annexGlobalCandidate (body : String) : Bool :=
  match AnnexGlobal.lex body with
  | .error _ => false
  | .ok ts =>
    match AnnexGlobal.parse ts with
    | some p => AnnexGlobal.checkKind false p
    | none => false

private def annexLocalCandidate (body : String) : Bool :=
  match AnnexLocal.lex body with
  | .error _ => false
  | .ok ts =>
    match AnnexLocal.parse ts with
    | some p => AnnexLocal.Contrast.ordinary p
    | none => false

private def annexNestedCandidate (body : String) : Bool :=
  match AnnexLocal.lex body with
  | .error _ => false
  | .ok ts =>
    match AnnexLocal.parse ts with
    | some p => AnnexLocal.Contrast.divergence p
    | none => false

private def annexDuplicateCandidate (body : String) : Bool :=
  match AnnexLocal.lex body with
  | .error _ => false
  | .ok ts =>
    match AnnexLocal.parse ts with
    | some p => AnnexLocal.Contrast.diagnostic p
    | none => false

private def annexCollisionCandidate (body : String) : Bool :=
  match AnnexLocal.lex body with
  | .error _ => false
  | .ok ts =>
    match AnnexLocal.parse ts with
    | some p => AnnexLocal.checkKind true p
    | none => false

private def thisForwardCandidate (body : String) : Bool :=
  match ThisForward.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisForward.parse ts with
    | some p => ThisForward.check p
    | none => false

private def thisForwardSloppyCandidate (body : String) : Bool :=
  match ThisForward.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisForward.parse ts with
    | some p => ThisForward.succeeds false p
    | none => false

private def thisNestSloppyCandidate (body : String) : Bool :=
  match ThisNest.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisNest.parse ts with
    | some p => ThisNest.succeeds false p
    | none => false

private def thisNestStrictCandidate (body : String) : Bool :=
  match ThisNest.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisNest.parse ts with
    | some p => ThisNest.succeeds true p
    | none => false

private def thisAccessorCandidate (body : String) : Bool :=
  match ThisAccessor.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisAccessor.parse ts with
    | some p => ThisAccessor.check p
    | none => false

private def thisAccessorSloppyCandidate (body : String) : Bool :=
  match ThisAccessor.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisAccessor.parse ts with
    | some p => ThisAccessor.succeeds false p
    | none => false

private def thisAccessorStrictCandidate (body : String) : Bool :=
  match ThisAccessor.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisAccessor.parse ts with
    | some p => ThisAccessor.succeeds true p
    | none => false

private def thisCreatedCandidate (body : String) : Bool :=
  match ThisCreated.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisCreated.parse ts with
    | some p => ThisCreated.check p
    | none => false

private def thisCreatedSloppyCandidate (body : String) : Bool :=
  match ThisCreated.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisCreated.parse ts with
    | some p => ThisCreated.succeeds false p
    | none => false

private def thisCreatedStrictCandidate (body : String) : Bool :=
  match ThisCreated.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisCreated.parse ts with
    | some p => ThisCreated.succeeds true p
    | none => false

private def thisDynamicCandidate (body : String) : Bool :=
  match ThisDynamic.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisDynamic.parse ts with
    | some p => ThisDynamic.check p
    | none => false

private def thisDynamicSloppyCandidate (body : String) : Bool :=
  match ThisDynamic.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisDynamic.parse ts with
    | some p => ThisDynamic.succeeds false p
    | none => false

private def thisDynamicStrictCandidate (body : String) : Bool :=
  match ThisDynamic.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisDynamic.parse ts with
    | some p => ThisDynamic.succeeds true p
    | none => false

private def thisReplaceCandidate (body : String) : Bool :=
  match ThisReplace.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisReplace.parse ts with
    | some p => ThisReplace.check p
    | none => false

private def thisReplaceSloppyCandidate (body : String) : Bool :=
  match ThisReplace.lex body with
  | .error _ => false
  | .ok ts =>
    match ThisReplace.parse ts with
    | some p => ThisReplace.succeeds false p
    | none => false

private def callActivationCandidate (body : String) : Bool :=
  match CallActivation.lex body with
  | .error _ => false
  | .ok ts =>
    match CallActivation.parse ts with
    | some p => CallActivation.check p
    | none => false

private def callActivationSloppyCandidate (body : String) : Bool :=
  match CallActivation.lex body with
  | .error _ => false
  | .ok ts =>
    match CallActivation.parse ts with
    | some p => CallActivation.succeeds false p
    | none => false

private def callActivationStrictCandidate (body : String) : Bool :=
  match CallActivation.lex body with
  | .error _ => false
  | .ok ts =>
    match CallActivation.parse ts with
    | some p => CallActivation.succeeds true p
    | none => false

private def activationScopeSloppyCandidate (body : String) : Bool :=
  match ActivationScope.lex body with
  | .error _ => false
  | .ok ts =>
    match ActivationScope.parse ts with
    | some p => ActivationScope.succeeds false p
    | none => false

private def activationScopeStrictCandidate (body : String) : Bool :=
  match ActivationScope.lex body with
  | .error _ => false
  | .ok ts =>
    match ActivationScope.parse ts with
    | some p => ActivationScope.succeeds true p
    | none => false

private def atomicAccessCandidate (body : String) : Bool :=
  match AtomicAccess.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicAccess.parse ts with
    | some p => AtomicAccess.checkAs .core p
    | none => false

private def atomicAccessTypedCandidate (body : String) : Bool :=
  match AtomicAccess.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicAccess.parse ts with
    | some p => AtomicAccess.checkAs .typed p
    | none => false

private def atomicAccessHelpersCandidate (body : String) : Bool :=
  match AtomicAccess.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicAccess.parse ts with
    | some p => AtomicAccess.checkAs .atomics p
    | none => false

private def atomicAccessBothCandidate (body : String) : Bool :=
  match AtomicAccess.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicAccess.parse ts with
    | some p => AtomicAccess.checkAs .both p
    | none => false

private def atomicCellCandidate (body : String) : Bool :=
  match AtomicCell.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicCell.parse ts with
    | some p => AtomicCell.checkAs true p
    | none => false

private def atomicCellTypedCandidate (body : String) : Bool :=
  match AtomicCell.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicCell.parse ts with
    | some p => AtomicCell.checkAs false p
    | none => false

private def atomicRejectCandidate (body : String) : Bool :=
  match AtomicReject.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicReject.parse ts with
    | some p => AtomicReject.check p
    | none => false

private def atomicRevalidateCandidate (body : String) : Bool :=
  match AtomicRevalidate.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicRevalidate.parse ts with
    | some p => AtomicRevalidate.check p
    | none => false

private def atomicPermitCandidate (body : String) : Bool :=
  match AtomicPermit.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicPermit.parse ts with
    | some p => AtomicPermit.check p
    | none => false

private def atomicWaitGateCandidate (body : String) : Bool :=
  match AtomicWaitGate.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicWaitGate.parse ts with
    | some p => AtomicWaitGate.check p
    | none => false

private def bufferSlotsCandidate (detached : Bool) (body : String) : Bool :=
  match BufferSlots.lex body with
  | .error _ => false
  | .ok ts =>
    match BufferSlots.parse ts with
    | some p => BufferSlots.approved detached p
    | none => false

private def bufferBoundaryCandidate (unresolved : Bool) (body : String) : Bool :=
  match BufferBoundary.lex body with
  | .error _ => false
  | .ok ts =>
    match BufferBoundary.parse ts with
    | some p => BufferBoundary.approved unresolved p
    | none => false

private def bufferAttemptCandidate (detached : Bool) (body : String) : Bool :=
  match BufferAttempt.lex body with
  | .error _ => false
  | .ok ts =>
    match BufferAttempt.parse ts with
    | some p => BufferAttempt.approved detached p
    | none => false

private def atomicWaitReceiverCandidate (body : String) : Bool :=
  match AtomicWaitReceiver.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicWaitReceiver.parse ts with
    | some p => AtomicWaitReceiver.checkAs false p
    | none => false

private def atomicWaitReceiverDetachCandidate (body : String) : Bool :=
  match AtomicWaitReceiver.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicWaitReceiver.parse ts with
    | some p => AtomicWaitReceiver.checkAs true p
    | none => false

private def atomicCapturedCandidate (body : String) : Bool :=
  match AtomicCaptured.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicCaptured.parse ts with
    | some p => AtomicCaptured.checkAs false p
    | none => false

private def atomicCapturedDetachCandidate (body : String) : Bool :=
  match AtomicCaptured.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicCaptured.parse ts with
    | some p => AtomicCaptured.checkAs true p
    | none => false

private def atomicImmediateCandidate (body : String) : Bool :=
  match AtomicImmediate.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicImmediate.parse ts with
    | some p => AtomicImmediate.check p
    | none => false

private def atomicNotifyCandidate (body : String) : Bool :=
  match AtomicNotify.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicNotify.parse ts with
    | some p => AtomicNotify.checkAs false p
    | none => false

private def atomicNotifyNaNCandidate (body : String) : Bool :=
  match AtomicNotify.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicNotify.parse ts with
    | some p => AtomicNotify.checkAs true p
    | none => false

private def atomicViewsCandidate (body : String) : Bool :=
  match AtomicViews.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicViews.parse ts with
    | some p => AtomicViews.check p
    | none => false

private def atomicStoreViewsCandidate (body : String) : Bool :=
  match AtomicStoreViews.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicStoreViews.parse ts with
    | some p => AtomicStoreViews.check p
    | none => false

private def atomicLockFreeCandidate (body : String) : Bool :=
  match AtomicLockFree.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicLockFree.parse ts with
    | some p => AtomicLockFree.checkAs .corners p
    | none => false

private def atomicLockFreeStableCandidate (body : String) : Bool :=
  match AtomicLockFree.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicLockFree.parse ts with
    | some p => AtomicLockFree.checkAs .stable p
    | none => false

private def atomicLockFreeBigCandidate (body : String) : Bool :=
  match AtomicLockFree.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicLockFree.parse ts with
    | some p => AtomicLockFree.checkAs .big p
    | none => false

private def atomicPauseCandidate (body : String) : Bool :=
  match AtomicPause.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicPause.parse ts with
    | some p => AtomicPause.checkAs .call p
    | none => false

private def atomicPauseConstructorCandidate (body : String) : Bool :=
  match AtomicPause.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicPause.parse ts with
    | some p => AtomicPause.checkAs .constructor p
    | none => false

private def atomicRetryCandidate (body : String) : Bool :=
  match AtomicRetry.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicRetry.parse ts with
    | some p => AtomicRetry.check p
    | none => false

private def atomicAgentCandidate (body : String) : Bool :=
  match AtomicAgent.lex body with
  | .error _ => false
  | .ok ts =>
    match AtomicAgent.parse ts with
    | some p => AtomicAgent.check p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["callMember"] => do
    guard (headerOK header)
    guard (callMemberCandidate body)
    return kind
  | ["callMemberSloppy"] => do
    guard (headerOK header)
    guard (callMemberSloppyCandidate body)
    return kind
  | ["callInvalid"] => do
    guard (headerOK header)
    guard (callInvalidCandidate body)
    return kind
  | ["newCapture"] => do
    guard (headerOK header)
    guard (newCaptureCandidate body)
    return kind
  | ["newCaptureRealm"] => do
    guard (headerOK header)
    guard (newCaptureRealmCandidate body)
    return kind
  | ["callActual"] => do
    guard (headerOK header)
    guard (callActualCandidate body)
    return kind
  | ["callOrderSloppy"] => do
    guard (headerOK header)
    guard (callOrderSloppyCandidate body)
    return kind
  | ["callOrder"] => do
    guard (headerOK header)
    guard (callOrderCandidate body)
    return kind
  | ["evalArguments"] => do
    guard (headerOK header)
    guard (evalArgumentsCandidate body)
    return kind
  | ["evalInheritedSloppy"] => do
    guard (headerOK header)
    guard (evalInheritedSloppyCandidate body)
    return kind
  | ["evalInheritedStrict"] => do
    guard (headerOK header)
    guard (evalInheritedStrictCandidate body)
    return kind
  | ["evalForeignSloppy"] => do
    guard (headerOK header)
    guard (evalForeignSloppyCandidate body)
    return kind
  | ["callCapture"] => do
    guard (headerOK header)
    guard (callCaptureCandidate body)
    return kind
  | ["callBaseSloppy"] => do
    guard (headerOK header)
    guard (callBaseSloppyCandidate body)
    return kind
  | ["referencePrimitiveRealm"] => do
    guard (headerOK header)
    guard (referencePrimitiveRealmCandidate body)
    return kind
  | ["referencePrimitive"] => do
    guard (headerOK header)
    guard (referencePrimitiveCandidate body)
    return kind
  | ["referenceMissing"] => do
    guard (headerOK header)
    guard (referenceMissingCandidate body)
    return kind
  | ["referenceMissingStrict"] => do
    guard (headerOK header)
    guard (referenceMissingStrictCandidate body)
    return kind
  | ["referenceDelete"] => do
    guard (headerOK header)
    guard (referenceDeleteCandidate body)
    return kind
  | ["referenceDeleteSloppy"] => do
    guard (headerOK header)
    guard (referenceDeleteSloppyCandidate body)
    return kind
  | ["referenceUpdate"] => do
    guard (headerOK header)
    guard (referenceUpdateCandidate body)
    return kind
  | ["referenceVoid"] => do
    guard (headerOK header)
    guard (referenceVoidCandidate body)
    return kind
  | ["referenceVoidSloppy"] => do
    guard (headerOK header)
    guard (referenceVoidSloppyCandidate body)
    return kind
  | ["referenceFields"] => do
    guard (headerOK header)
    guard (referenceFieldsCandidate body)
    return kind
  | ["referenceLineage"] => do
    guard (headerOK header)
    guard (referenceLineageCandidate body)
    return kind
  | ["referenceCounter"] => do
    guard (headerOK header)
    guard (referenceCounterCandidate body)
    return kind
  | ["referenceAliases"] => do
    guard (headerOK header)
    guard (referenceAliasesCandidate body)
    return kind
  | ["accessorBuiltin"] => do
    guard (headerOK header)
    guard (accessorBuiltinCandidate body)
    return kind
  | ["accessorCatalogue"] => do
    guard (headerOK header)
    guard (accessorCatalogueCandidate body)
    return kind
  | ["objectAttributesSloppy"] => do
    guard (headerOK header)
    guard (objectAttributesSloppyCandidate body)
    return kind
  | ["objectAttributes"] => do
    guard (headerOK header)
    guard (objectAttributesCandidate body)
    return kind
  | ["operatorTypeof"] => do
    guard (headerOK header)
    guard (operatorTypeofCandidate body)
    return kind
  | ["operatorTypeofFunction"] => do
    guard (headerOK header)
    guard (operatorTypeofFunctionCandidate body)
    return kind
  | ["evalSpacing"] => do
    guard (headerOK header)
    guard (evalSpacingCandidate body)
    return kind
  | ["stringUnits"] => do
    guard (headerOK header)
    guard (stringUnitsCandidate body)
    return kind
  | ["stringLegacySloppy"] => do
    guard (headerOK header)
    guard (stringLegacySloppyCandidate body)
    return kind
  | ["stringLineEval"] => do
    guard (headerOK header)
    guard (stringLineEvalCandidate body)
    return kind
  | ["stringPair"] => do
    guard (headerOK header)
    guard (stringPairCandidate body)
    return kind
  | ["equalityHook"] => do
    guard (headerOK header)
    guard (equalityHookCandidate body)
    return kind
  | ["equalityIdentity"] => do
    guard (headerOK header)
    guard (equalityIdentityCandidate body)
    return kind
  | ["equalityThrow"] => do
    guard (headerOK header)
    guard (equalityThrowCandidate body)
    return kind
  | ["equalityEval"] => do
    guard (headerOK header)
    guard (equalityEvalCandidate body)
    return kind
  | ["listActuals"] => do
    guard (headerOK header)
    guard (listActualsCandidate body)
    return kind
  | ["numberGlobals"] => do
    guard (headerOK header)
    guard (numberGlobalsCandidate body)
    return kind
  | ["numberGlobalsSloppy"] => do
    guard (headerOK header)
    guard (numberGlobalsSloppyCandidate body)
    return kind
  | ["gradualUnderflow"] => do
    guard (headerOK header)
    guard (gradualUnderflowCandidate body)
    return kind
  | ["annexBarrier"] => do
    guard (headerOK header)
    guard (annexBarrierCandidate body)
    return kind
  | ["annexScript"] => do
    guard (headerOK header)
    guard (annexScriptCandidate body)
    return kind
  | ["annexParameter"] => do
    guard (headerOK header)
    guard (annexParameterCandidate body)
    return kind
  | ["annexCapture"] => do
    guard (headerOK header)
    guard (annexCaptureCandidate body)
    return kind
  | ["annexGlobal"] => do
    guard (headerOK header)
    guard (annexGlobalCandidate body)
    return kind
  | ["annexLocal"] => do
    guard (headerOK header)
    guard (annexLocalCandidate body)
    return kind
  | ["annexCollision"] => do
    guard (headerOK header)
    guard (annexCollisionCandidate body)
    return kind
  | ["thisForward"] => do
    guard (headerOK header)
    guard (thisForwardCandidate body)
    return kind
  | ["thisForwardSloppy"] => do
    guard (headerOK header)
    guard (thisForwardSloppyCandidate body)
    return kind
  | ["thisNestSloppy"] => do
    guard (headerOK header)
    guard (thisNestSloppyCandidate body)
    return kind
  | ["thisNestStrict"] => do
    guard (headerOK header)
    guard (thisNestStrictCandidate body)
    return kind
  | ["thisAccessor"] => do
    guard (headerOK header)
    guard (thisAccessorCandidate body)
    return kind
  | ["thisAccessorStrict"] => do
    guard (headerOK header)
    guard (thisAccessorStrictCandidate body)
    return kind
  | ["thisAccessorSloppy"] => do
    guard (headerOK header)
    guard (thisAccessorSloppyCandidate body)
    return kind
  | ["thisCreatedSloppy"] => do
    guard (headerOK header)
    guard (thisCreatedSloppyCandidate body)
    return kind
  | ["thisCreatedStrict"] => do
    guard (headerOK header)
    guard (thisCreatedStrictCandidate body)
    return kind
  | ["thisCreated"] => do
    guard (headerOK header)
    guard (thisCreatedCandidate body)
    return kind
  | ["thisDynamicStrict"] => do
    guard (headerOK header)
    guard (thisDynamicStrictCandidate body)
    return kind
  | ["thisDynamicSloppy"] => do
    guard (headerOK header)
    guard (thisDynamicSloppyCandidate body)
    return kind
  | ["thisDynamic"] => do
    guard (headerOK header)
    guard (thisDynamicCandidate body)
    return kind
  | ["thisReplace"] => do
    guard (headerOK header)
    guard (thisReplaceCandidate body)
    return kind
  | ["thisReplaceSloppy"] => do
    guard (headerOK header)
    guard (thisReplaceSloppyCandidate body)
    return kind
  | ["callActivationSloppy"] => do
    guard (headerOK header)
    guard (callActivationSloppyCandidate body)
    return kind
  | ["callActivation"] => do
    guard (headerOK header)
    guard (callActivationCandidate body)
    return kind
  | ["callActivationStrict"] => do
    guard (headerOK header)
    guard (callActivationStrictCandidate body)
    return kind
  | ["activationScopeStrict"] => do
    guard (headerOK header)
    guard (activationScopeStrictCandidate body)
    return kind
  | ["activationScopeSloppy"] => do
    guard (headerOK header)
    guard (activationScopeSloppyCandidate body)
    return kind
  | ["atomicAccessBoth"] => do
    guard (headerOK header)
    guard (atomicAccessBothCandidate body)
    return kind
  | ["atomicAccessHelpers"] => do
    guard (headerOK header)
    guard (atomicAccessHelpersCandidate body)
    return kind
  | ["atomicAccessTyped"] => do
    guard (headerOK header)
    guard (atomicAccessTypedCandidate body)
    return kind
  | ["atomicAccess"] => do
    guard (headerOK header)
    guard (atomicAccessCandidate body)
    return kind
  | ["atomicCellTyped"] => do
    guard (headerOK header)
    guard (atomicCellTypedCandidate body)
    return kind
  | ["atomicCell"] => do
    guard (headerOK header)
    guard (atomicCellCandidate body)
    return kind
  | ["atomicReject"] => do
    guard (headerOK header)
    guard (atomicRejectCandidate body)
    return kind
  | ["atomicRevalidate"] => do
    guard (headerOK header)
    guard (atomicRevalidateCandidate body)
    return kind
  | ["atomicPermit"] => do
    guard (headerOK header)
    guard (atomicPermitCandidate body)
    return kind
  | ["atomicWaitGate"] => do
    guard (headerOK header)
    guard (atomicWaitGateCandidate body)
    return kind
  | ["bufferMove"] => do
    guard (headerOK header)
    let .ok ts := BufferMove.lex body | none
    let p ← BufferMove.parse ts
    guard (BufferMove.check p)
    return kind
  | ["bufferSpecies"] => do
    guard (headerOK header)
    let .ok ts := BufferSpecies.lex body | none
    let p ← BufferSpecies.parse ts
    guard (BufferSpecies.check p)
    return kind
  | ["bufferSlice"] => do
    guard (headerOK header)
    let .ok ts := BufferSlice.lex body | none
    let p ← BufferSlice.parse ts
    guard (BufferSlice.check p)
    return kind
  | ["bufferView"] | ["bufferViewTyped"] => do
    guard (headerOK header)
    let .ok ts := BufferView.lex body | none
    let p ← BufferView.parse ts
    guard (BufferView.approved (kind == "bufferViewTyped") p)
    return kind
  | ["bufferBuild"] => do
    guard (headerOK header)
    let .ok ts := BufferBuild.lex body | none
    let p ← BufferBuild.parse ts
    guard (BufferBuild.check p)
    return kind
  | ["bufferTarget"] | ["bufferTargetEmpty"] => do
    guard (headerOK header)
    let .ok ts := BufferTarget.lex body | none
    let p ← BufferTarget.parse ts
    guard (BufferTarget.approved (kind == "bufferTargetEmpty") p)
    return kind
  | ["bufferIndex"] => do
    guard (headerOK header)
    let .ok ts := BufferIndex.lex body | none
    let p ← BufferIndex.parse ts
    guard (BufferIndex.check p)
    return kind
  | ["uint8Hex"] | ["uint8HexArray"] => do
    guard (headerOK header)
    let .ok ts := Uint8Hex.lex body | none
    let p ← Uint8Hex.parse ts
    guard (Uint8Hex.approved (kind == "uint8HexArray") p)
    return kind
  | ["uint8Guard"] | ["uint8GuardConstructor"] | ["uint8GuardDetach"] => do
    guard (headerOK header)
    let .ok ts := Uint8Guard.lex body | none
    let p ← Uint8Guard.parse ts
    guard (Uint8Guard.approved (if kind == "uint8GuardConstructor" then .constructor else if kind == "uint8GuardDetach" then .detach else .string) p)
    return kind
  | ["uint8Brand"] => do
    guard (headerOK header)
    let .ok ts := Uint8Brand.lex body | none
    let p ← Uint8Brand.parse ts
    guard (Uint8Brand.approved p)
    return kind
  | ["bufferMeta"] | ["bufferMetaProperties"] => do
    guard (headerOK header)
    let .ok ts := BufferMeta.lex body | none
    let p ← BufferMeta.parse ts
    guard (BufferMeta.approved (kind == "bufferMetaProperties") p)
    return kind
  | ["bufferSlots"] | ["bufferSlotsDetach"] => do
    guard (headerOK header)
    guard (bufferSlotsCandidate (kind == "bufferSlotsDetach") body)
    return kind
  | ["bufferResize"] | ["bufferUnbound"] => do
    guard (headerOK header)
    guard (bufferBoundaryCandidate (kind == "bufferUnbound") body)
    return kind
  | ["bufferAttempt"] | ["bufferAttemptDetach"] => do
    guard (headerOK header)
    guard (bufferAttemptCandidate (kind == "bufferAttemptDetach") body)
    return kind
  | ["atomicWaitReceiver"] => do
    guard (headerOK header)
    guard (atomicWaitReceiverCandidate body)
    return kind
  | ["atomicWaitReceiverDetach"] => do
    guard (headerOK header)
    guard (atomicWaitReceiverDetachCandidate body)
    return kind
  | ["atomicCapturedDetach"] => do
    guard (headerOK header)
    guard (atomicCapturedDetachCandidate body)
    return kind
  | ["atomicCaptured"] => do
    guard (headerOK header)
    guard (atomicCapturedCandidate body)
    return kind
  | ["atomicImmediate"] => do
    guard (headerOK header)
    guard (atomicImmediateCandidate body)
    return kind
  | ["atomicNotify"] => do
    guard (headerOK header)
    guard (atomicNotifyCandidate body)
    return kind
  | ["atomicNotifyNaN"] => do
    guard (headerOK header)
    guard (atomicNotifyNaNCandidate body)
    return kind
  | ["atomicViews"] => do
    guard (headerOK header)
    guard (atomicViewsCandidate body)
    return kind
  | ["atomicStoreViews"] => do
    guard (headerOK header)
    guard (atomicStoreViewsCandidate body)
    return kind
  | ["atomicLockFreeBig"] => do
    guard (headerOK header)
    guard (atomicLockFreeBigCandidate body)
    return kind
  | ["atomicLockFree"] => do
    guard (headerOK header)
    guard (atomicLockFreeCandidate body)
    return kind
  | ["atomicLockFreeStable"] => do
    guard (headerOK header)
    guard (atomicLockFreeStableCandidate body)
    return kind
  | ["atomicPauseConstructor"] => do
    guard (headerOK header)
    guard (atomicPauseConstructorCandidate body)
    return kind
  | ["atomicPause"] => do
    guard (headerOK header)
    guard (atomicPauseCandidate body)
    return kind
  | ["atomicRetry"] => do
    guard (headerOK header)
    guard (atomicRetryCandidate body)
    return kind
  | ["atomicAgent"] => do
    guard (headerOK header)
    guard (atomicAgentCandidate body)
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
