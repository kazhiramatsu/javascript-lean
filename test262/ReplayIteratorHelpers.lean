import ReplayBasis
import Test262IteratorScope
import Test262IteratorAsyncMeta
import Test262IteratorMembers
import Test262IteratorBoolean
import Test262IteratorFind
import Test262IteratorMutate
import Test262IteratorCells
import Test262IteratorBuild
import Test262IteratorMap
import Test262IteratorCopy
import Test262IteratorDetach
import Test262IteratorArrayMeta
import Test262IteratorBuffer
import Test262IteratorActuals
import Test262IteratorReentry
import Test262IteratorIndexed
import Test262IteratorConcatSteps
import Test262IteratorConcatMeta
import Test262IteratorConcatArrays
import Test262IteratorConcatOpen
import Test262IteratorConcat
import Test262IteratorLimit
import Test262IteratorCounter
import Test262IteratorNested
import Test262IteratorInner
import Test262IteratorBox
import Test262IteratorObserver
import Test262IteratorFrom
import Test262IteratorProps
import Test262IteratorShape
import Test262IteratorAccess
import Test262IteratorArguments
import Test262IteratorStream
import Test262IteratorTrace
import Test262IteratorResume
import Test262IteratorGuard
import Test262IteratorPlan

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "iteratorPlanSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorPlan.lexAll body | throwError "unsupported iteratorPlan token"
  let some p := IteratorPlan.parse ts | throwError "unsupported iteratorPlan script"
  return Lean.toExpr (ts,p)

elab "iteratorGuardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorGuard.lexAll body | throwError "unsupported iteratorGuard token"
  let some p := IteratorGuard.parse ts | throwError "unsupported iteratorGuard script"
  return Lean.toExpr (ts,p)

elab "iteratorResumeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorResume.lexAll body | throwError "unsupported iteratorResume token"
  let some p := IteratorResume.parse ts | throwError "unsupported iteratorResume script"
  return Lean.toExpr (ts,p)

elab "iteratorTraceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorTrace.lexAll body | throwError "unsupported iteratorTrace token"
  let some p := IteratorTrace.parse ts | throwError "unsupported iteratorTrace script"
  return Lean.toExpr (ts,p)

elab "iteratorStreamSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorStream.lexAll body | throwError "unsupported iteratorStream token"
  let some p := IteratorStream.parse ts | throwError "unsupported iteratorStream script"
  return Lean.toExpr (ts,p)

elab "iteratorStreamArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorStream.lexAll body | throwError "unsupported iteratorStreamArray token"
  let some p := IteratorStream.parse ts | throwError "unsupported iteratorStreamArray script"
  return Lean.toExpr (ts,p)

elab "iteratorArgumentsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorArguments.lexAll body | throwError "unsupported iteratorArguments token"
  let some p := IteratorArguments.parse ts | throwError "unsupported iteratorArguments script"
  return Lean.toExpr (ts,p)

elab "iteratorAccessSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorAccess.lexAll body | throwError "unsupported iteratorAccess token"
  let some p := IteratorAccess.parse ts | throwError "unsupported iteratorAccess script"
  return Lean.toExpr (ts,p)

elab "iteratorAccessArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorAccess.lexAll body | throwError "unsupported iteratorAccessArray token"
  let some p := IteratorAccess.parse ts | throwError "unsupported iteratorAccessArray script"
  return Lean.toExpr (ts,p)

elab "iteratorShapeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorShape.lexAll body | throwError "unsupported iteratorShape token"
  let some p := IteratorShape.parse ts | throwError "unsupported iteratorShape script"
  return Lean.toExpr (ts,p)

elab "iteratorPropsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorProps.lexAll body | throwError "unsupported iteratorProps token"
  let some p := IteratorProps.parse ts | throwError "unsupported iteratorProps script"
  return Lean.toExpr (ts,p)

elab "iteratorMetadataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorProps.lexAll body | throwError "unsupported iteratorMetadata token"
  let some p := IteratorProps.parse ts | throwError "unsupported iteratorMetadata script"
  return Lean.toExpr (ts,p)

elab "iteratorDisposeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorProps.lexAll body | throwError "unsupported iteratorDispose token"
  let some p := IteratorProps.parse ts | throwError "unsupported iteratorDispose script"
  return Lean.toExpr (ts,p)

elab "iteratorDisposeMetadataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorProps.lexAll body | throwError "unsupported iteratorDisposeMetadata token"
  let some p := IteratorProps.parse ts | throwError "unsupported iteratorDisposeMetadata script"
  return Lean.toExpr (ts,p)

elab "iteratorFromSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorFrom.lexAll body | throwError "unsupported iteratorFrom token"
  let some p := IteratorFrom.parse ts | throwError "unsupported iteratorFrom script"
  return Lean.toExpr (ts,p)

elab "iteratorFromArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorFrom.lexAll body | throwError "unsupported iteratorFromArray token"
  let some p := IteratorFrom.parse ts | throwError "unsupported iteratorFromArray script"
  return Lean.toExpr (ts,p)

elab "iteratorObserverSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorObserver.lexAll body | throwError "unsupported iteratorObserver token"
  let some p := IteratorObserver.parse ts | throwError "unsupported iteratorObserver script"
  return Lean.toExpr (ts,p)

elab "iteratorBoxSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorBox.lexAll body | throwError "unsupported iteratorBox token"
  let some p := IteratorBox.parse ts | throwError "unsupported iteratorBox script"
  return Lean.toExpr (ts,p)

elab "iteratorInnerSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorInner.lexAll body | throwError "unsupported iteratorInner token"
  let some p := IteratorInner.parse ts | throwError "unsupported iteratorInner script"
  return Lean.toExpr (ts,p)

elab "iteratorNestedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorNested.lexAll body | throwError "unsupported iteratorNested token"
  let some p := IteratorNested.parse ts | throwError "unsupported iteratorNested script"
  return Lean.toExpr (ts,p)

elab "iteratorCounterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorCounter.lexAll body | throwError "unsupported iteratorCounter token"
  let some p := IteratorCounter.parse ts | throwError "unsupported iteratorCounter script"
  return Lean.toExpr (ts,p)

elab "iteratorCounterArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorCounter.lexAll body | throwError "unsupported iteratorCounterArray token"
  let some p := IteratorCounter.parse ts | throwError "unsupported iteratorCounterArray script"
  return Lean.toExpr (ts,p)

elab "iteratorLimitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorLimit.lexAll body | throwError "unsupported iteratorLimit token"
  let some p := IteratorLimit.parse ts | throwError "unsupported iteratorLimit script"
  return Lean.toExpr (ts,p)

elab "iteratorLimitArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorLimit.lexAll body | throwError "unsupported iteratorLimitArray token"
  let some p := IteratorLimit.parse ts | throwError "unsupported iteratorLimitArray script"
  return Lean.toExpr (ts,p)

elab "iteratorConcatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorConcat.lexAll body | throwError "unsupported iteratorConcat token"
  let some p := IteratorConcat.parse ts | throwError "unsupported iteratorConcat script"
  return Lean.toExpr (ts,p)

elab "iteratorConcatOpenSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorConcatOpen.lexAll body | throwError "unsupported iteratorConcatOpen token"
  let some p := IteratorConcatOpen.parse ts | throwError "unsupported iteratorConcatOpen script"
  return Lean.toExpr (ts,p)

elab "iteratorConcatSequenceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorConcatArrays.lexAll body | throwError "unsupported iteratorConcatSequence token"
  let some p := IteratorConcatArrays.parse ts | throwError "unsupported iteratorConcatSequence script"
  return Lean.toExpr (ts,p)

elab "iteratorConcatArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorConcatArrays.lexAll body | throwError "unsupported iteratorConcatArray token"
  let some p := IteratorConcatArrays.parse ts | throwError "unsupported iteratorConcatArray script"
  return Lean.toExpr (ts,p)

elab "iteratorConcatShapeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorConcatMeta.lexAll body | throwError "unsupported iteratorConcatShape token"
  let some p := IteratorConcatMeta.parse ts | throwError "unsupported iteratorConcatShape script"
  return Lean.toExpr (ts,p)

elab "iteratorConcatMetaSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorConcatMeta.lexAll body | throwError "unsupported iteratorConcatMeta token"
  let some p := IteratorConcatMeta.parse ts | throwError "unsupported iteratorConcatMeta script"
  return Lean.toExpr (ts,p)

elab "iteratorConcatStepsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorConcatSteps.lexAll body | throwError "unsupported iteratorConcatSteps token"
  let some p := IteratorConcatSteps.parse ts | throwError "unsupported iteratorConcatSteps script"
  return Lean.toExpr (ts,p)

elab "iteratorIndexedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorIndexed.lexAll body | throwError "unsupported iteratorIndexed token"
  let some p := IteratorIndexed.parse ts | throwError "unsupported iteratorIndexed script"
  return Lean.toExpr (ts,p)

elab "iteratorReentrySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorReentry.lexAll body | throwError "unsupported iteratorReentry token"
  let some p := IteratorReentry.parse ts | throwError "unsupported iteratorReentry script"
  return Lean.toExpr (ts,p)

elab "iteratorActualsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorActuals.lexAll body | throwError "unsupported iteratorActuals token"
  let some p := IteratorActuals.parse ts | throwError "unsupported iteratorActuals script"
  return Lean.toExpr (ts,p)

elab "iteratorBufferSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorBuffer.lexAll body | throwError "unsupported iteratorBuffer token"
  let some p := IteratorBuffer.parse ts | throwError "unsupported iteratorBuffer script"
  return Lean.toExpr (ts,p)

elab "iteratorArrayMetaSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorArrayMeta.lexAll body | throwError "unsupported iteratorArrayMeta token"
  let some p := IteratorArrayMeta.parse ts | throwError "unsupported iteratorArrayMeta script"
  return Lean.toExpr (ts,p)

elab "iteratorArrayCtorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorArrayMeta.lexAll body | throwError "unsupported iteratorArrayCtor token"
  let some p := IteratorArrayMeta.parse ts | throwError "unsupported iteratorArrayCtor script"
  return Lean.toExpr (ts,p)

elab "iteratorDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorDetach.lexAll body | throwError "unsupported iteratorDetach token"
  let some p := IteratorDetach.parse ts | throwError "unsupported iteratorDetach script"
  return Lean.toExpr (ts,p)

elab "iteratorCopySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorCopy.lexAll body | throwError "unsupported iteratorCopy token"
  let some p := IteratorCopy.parse ts | throwError "unsupported iteratorCopy script"
  return Lean.toExpr (ts,p)

elab "iteratorMapSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorMap.lexAll body | throwError "unsupported iteratorMap token"
  let some p := IteratorMap.parse ts | throwError "unsupported iteratorMap script"
  return Lean.toExpr (ts,p)

elab "iteratorMapSloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorMap.lexAll body | throwError "unsupported iteratorMapSloppy token"
  let some p := IteratorMap.parse ts | throwError "unsupported iteratorMapSloppy script"
  return Lean.toExpr (ts,p)

elab "iteratorMapStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorMap.lexAll body | throwError "unsupported iteratorMapStrict token"
  let some p := IteratorMap.parse ts | throwError "unsupported iteratorMapStrict script"
  return Lean.toExpr (ts,p)

elab "iteratorBuildSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorBuild.lexAll body | throwError "unsupported iteratorBuild token"
  let some p := IteratorBuild.parse ts | throwError "unsupported iteratorBuild script"
  return Lean.toExpr (ts,p)

elab "iteratorBuildPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorBuild.lexAll body | throwError "unsupported iteratorBuildProperties token"
  let some p := IteratorBuild.parse ts | throwError "unsupported iteratorBuildProperties script"
  return Lean.toExpr (ts,p)

elab "iteratorCellsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorCells.lexAll body | throwError "unsupported iteratorCells token"
  let some p := IteratorCells.parse ts | throwError "unsupported iteratorCells script"
  return Lean.toExpr (ts,p)

elab "iteratorCellsArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorCells.lexAll body | throwError "unsupported iteratorCellsArray token"
  let some p := IteratorCells.parse ts | throwError "unsupported iteratorCellsArray script"
  return Lean.toExpr (ts,p)

elab "iteratorMutateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorMutate.lexAll body | throwError "unsupported iteratorMutate token"
  let some p := IteratorMutate.parse ts | throwError "unsupported iteratorMutate script"
  return Lean.toExpr (ts,p)

elab "iteratorFindSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorFind.lexAll body | throwError "unsupported iteratorFind token"
  let some p := IteratorFind.parse ts | throwError "unsupported iteratorFind script"
  return Lean.toExpr (ts,p)

elab "iteratorFindStrictSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorFind.lexAll body | throwError "unsupported iteratorFindStrict token"
  let some p := IteratorFind.parse ts | throwError "unsupported iteratorFindStrict script"
  return Lean.toExpr (ts,p)

elab "iteratorFindSloppySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorFind.lexAll body | throwError "unsupported iteratorFindSloppy token"
  let some p := IteratorFind.parse ts | throwError "unsupported iteratorFindSloppy script"
  return Lean.toExpr (ts,p)

elab "iteratorBooleanSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorBoolean.lexAll body | throwError "unsupported iteratorBoolean token"
  let some p := IteratorBoolean.parse ts | throwError "unsupported iteratorBoolean script"
  return Lean.toExpr (ts,p)

elab "iteratorBooleanArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorBoolean.lexAll body | throwError "unsupported iteratorBooleanArray token"
  let some p := IteratorBoolean.parse ts | throwError "unsupported iteratorBooleanArray script"
  return Lean.toExpr (ts,p)

elab "iteratorMembersSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorMembers.lexAll body | throwError "unsupported iteratorMembers token"
  let some p := IteratorMembers.parse ts | throwError "unsupported iteratorMembers script"
  return Lean.toExpr (ts,p)

elab "iteratorMembersPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorMembers.lexAll body | throwError "unsupported iteratorMembersProperties token"
  let some p := IteratorMembers.parse ts | throwError "unsupported iteratorMembersProperties script"
  return Lean.toExpr (ts,p)

elab "iteratorAsyncMetaSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorAsyncMeta.lexAll body | throwError "unsupported iteratorAsyncMeta token"
  let some p := IteratorAsyncMeta.parse ts | throwError "unsupported iteratorAsyncMeta script"
  return Lean.toExpr (ts,p)

elab "iteratorAsyncCtorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorAsyncMeta.lexAll body | throwError "unsupported iteratorAsyncCtor token"
  let some p := IteratorAsyncMeta.parse ts | throwError "unsupported iteratorAsyncCtor script"
  return Lean.toExpr (ts,p)

elab "iteratorScopeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorScope.lexAll body | throwError "unsupported iteratorScope token"
  let some p := IteratorScope.parse ts | throwError "unsupported iteratorScope script"
  return Lean.toExpr (ts,p)
