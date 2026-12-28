import Test262AsyncIteratorCopy
import Test262AsyncIteratorReject
import Test262AsyncIteratorClose
import Test262AsyncIteratorWait
import Test262AsyncIteratorThenable
import Test262AsyncIteratorMap
import Test262AsyncIteratorConstruct
import Test262KeyedExtras
import Test262ClassNative
import Test262ClassBound
import Test262ClassRegExp
import Test262WeakTarget
import Test262WeakConstruct
import Test262WeakFresh
import Test262WeakLife
import Test262KeyedShape
import Test262KeyedAdder
import Test262KeyedConstructor
import Test262StringIterationError
import Test262KeyedEffects
import Test262StringIteration
import Test262KeyedLike
import Test262StringTrimCallable
import Test262KeyedCombine
import Test262StringTrimTypes
import Test262StringTrimJoin
import Test262StringTrimBox
import Test262KeyedRecord
import Test262KeyedEach
import Test262KeyedIterator
import Test262IteratorGuard
import Test262IteratorResume
import Test262IteratorTrace
import Test262IteratorStream
import Test262IteratorArguments
import Test262IteratorAccess
import Test262IteratorShape
import Test262IteratorProps
import Test262IteratorFrom
import Test262IteratorObserver
import Test262IteratorBox
import Test262IteratorInner
import Test262IteratorNested
import Test262IteratorCounter
import Test262IteratorLimit
import Test262IteratorConcat
import Test262IteratorConcatOpen
import Test262IteratorConcatArrays
import Test262IteratorConcatMeta
import Test262IteratorConcatSteps
import Test262IteratorIndexed
import Test262IteratorReentry
import Test262IteratorActuals
import Test262IteratorPlan
import Test262KeyedTable
import Test262KeyedBrand
import Test262KeyedValidCompact
import Test262KeyedInsert
import Test262KeyedRequest
import Test262IteratorBuffer
import Test262IteratorArrayMeta
import Test262IteratorDetach
import Test262IteratorResize
import Test262IteratorRegrow
import Test262IteratorLocate
import Test262IteratorStable
import Test262IteratorAttempt
import Test262IteratorResizeCallback
import Test262IteratorCopy
import Test262IteratorMap
import Test262IteratorBuild
import Test262IteratorCells
import Test262IteratorMutate
import Test262IteratorFind
import Test262IteratorBoolean
import Test262IteratorMembers
import Test262IteratorAsyncMeta
import Test262IteratorScope
import Lean.Data.Json

/- These specialized grammars check the entire body. For compound
routes the runner forwards an unrecognized source to the general
selector with its original tags and bytes. -/
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def keyedIteratorCandidate (body : String) : Bool :=
  match KeyedIterator.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedIterator.parse ts with
    | some p => p.both
    | none => false

private def keyedEachCandidate (body : String) : Bool :=
  match KeyedEach.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedEach.parse ts with
    | some p => p.both
    | none => false

private def keyedRecordCandidate (body : String) : Bool :=
  match KeyedRecord.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedRecord.parse ts with
    | some p => p.both
    | none => false

private def keyedCombineCandidate (body : String) : Bool :=
  match KeyedCombine.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedCombine.parse ts with
    | some p => p.both
    | none => false

private def keyedCombineArrayCandidate (body : String) : Bool :=
  match KeyedCombine.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedCombine.parse ts with
    | some p => p.helpers
    | none => false

private def keyedLikeCandidate (body : String) : Bool :=
  match KeyedLike.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedLike.parse ts with
    | some p => p.both
    | none => false

private def keyedLikeArrayCandidate (body : String) : Bool :=
  match KeyedLike.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedLike.parse ts with
    | some p => p.helpers
    | none => false

private def keyedEffectsCandidate (body : String) : Bool :=
  match KeyedEffects.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedEffects.parse ts with
    | some p => p.both
    | none => false

private def keyedEffectsArrayCandidate (body : String) : Bool :=
  match KeyedEffects.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedEffects.parse ts with
    | some p => p.helpers
    | none => false

private def keyedConstructorCandidate (body : String) : Bool :=
  match KeyedConstructor.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedConstructor.parse ts with
    | some p => p.both
    | none => false

private def keyedAdderCandidate (body : String) : Bool :=
  match KeyedAdder.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedAdder.parse ts with
    | some p => p.both
    | none => false

private def keyedAdderArrayCandidate (body : String) : Bool :=
  match KeyedAdder.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedAdder.parse ts with
    | some p => p.helpers
    | none => false

private def keyedShapeCandidate (body : String) : Bool :=
  match KeyedShape.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedShape.parse ts with
    | some p => p.both
    | none => false

private def keyedShapePropertiesCandidate (body : String) : Bool :=
  match KeyedShape.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedShape.parse ts with
    | some p => p.helpers
    | none => false

private def keyedShapeConstructorsCandidate (body : String) : Bool :=
  match KeyedShape.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedShape.parse ts with
    | some p => p.constructors
    | none => false

private def keyedValidCandidate (body : String) : Bool :=
  Id.run do
    let first :: blocks := body.splitOn "\n{" | return false
    if blocks.isEmpty then return false
    let lines := first.splitOn "\n" ++ blocks.map (fun t => "{" ++ t)
    if body != KeyedValid.Segments.join lines then return false
    let some items := lines.mapM (fun text =>
      match KeyedValid.Compact.hint text with
      | some p => some p.item
      | none => KeyedValid.Segments.decode text) | return false
    return KeyedValid.Segments.check [] false items

private def keyedValidNaNCandidate (body : String) : Bool :=
  match KeyedValid.lexAll body with
  | .ok ts => KeyedValid.NanInputs.accept ts
  | .error _ => false

private def keyedTableCandidate (body : String) : Bool :=
  match KeyedTable.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedTable.parse ts with
    | some p => p.both
    | none => false

private def keyedBrandCandidate (body : String) : Bool :=
  match KeyedBrand.lexAll body with
  | .error _ => false
  | .ok ts =>
    match KeyedBrand.parse ts with
    | some p => p.both
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["keyedValidNaN"] => do
    guard (headerOK header && keyedValidNaNCandidate body)
    return kind
  | ["keyedExtrasArray"] => do
    guard (headerOK header)
    let .ok ts := KeyedExtras.lexAll body | none
    let p ← KeyedExtras.parse ts
    guard p.helpers
    return kind
  | ["classNative"] | ["classNativeTyped"] => do
    guard (headerOK header)
    let .ok ts := ClassNative.lexAll body | none
    let p ← ClassNative.parse ts
    guard (if kind == "classNative" then p.both else p.helpers)
    return kind
  | ["classBound"] => do
    guard (headerOK header)
    let .ok ts := ClassBound.lexAll body | none
    let p ← ClassBound.parse ts
    guard p.both
    return kind
  | ["classRegExp"] | ["classRegExpProperties"] => do
    guard (headerOK header)
    let .ok ts := ClassRegExp.lexAll body | none
    let p ← ClassRegExp.parse ts
    guard (if kind == "classRegExp" then p.both else p.helpers)
    return kind
  | ["weakTarget"] => do
    guard (headerOK header)
    let .ok ts := WeakTarget.lexAll body | none
    let p ← WeakTarget.parse ts
    guard p.both
    return kind
  | ["weakConstruct"] => do
    guard (headerOK header)
    let .ok ts := WeakConstruct.lexAll body | none
    let p ← WeakConstruct.parse ts
    guard p.both
    return kind
  | ["weakFresh"] => do
    guard (headerOK header)
    let .ok ts := WeakFresh.lexAll body | none
    let p ← WeakFresh.parse ts
    guard p.both
    return kind
  | ["iteratorGuardArray"] => do
    guard (headerOK header)
    if let .ok ts := IteratorConcatArrays.lexAll body then
      if let some p := IteratorConcatArrays.parse ts then
        if p.helpers then return "iteratorConcatArray"
    if let .ok ts := IteratorLimit.lexAll body then
      if let some p := IteratorLimit.parse ts then
        if p.helpers then return "iteratorLimitArray"
    if let .ok ts := IteratorCounter.lexAll body then
      if let some p := IteratorCounter.parse ts then
        if p.helpers then return "iteratorCounterArray"
    if let .ok ts := IteratorInner.lexAll body then
      if let some p := IteratorInner.parse ts then
        if p.both then return "iteratorInner"
    if let .ok ts := IteratorBox.lexAll body then
      if let some p := IteratorBox.parse ts then
        if p.both then return "iteratorBox"
    if let .ok ts := IteratorFrom.lexAll body then
      if let some p := IteratorFrom.parse ts then
        if p.helpers then return "iteratorFromArray"
    if let .ok ts := IteratorAccess.lexAll body then
      if let some p := IteratorAccess.parse ts then
        if p.helpers then return "iteratorAccessArray"
    if let .ok ts := IteratorStream.lexAll body then
      if let some p := IteratorStream.parse ts then
        if p.helpers then return "iteratorStreamArray"
    let .ok ts := IteratorGuard.lexAll body | none
    let p ← IteratorGuard.parse ts
    guard p.helpers
    return kind
  | ["iteratorMetadata"] => do
    guard (headerOK header)
    if let .ok ts := IteratorConcatMeta.lexAll body then
      if let some p := IteratorConcatMeta.parse ts then
        if p.helpers then return "iteratorConcatMeta"
    let .ok ts := IteratorProps.lexAll body | none
    let p ← IteratorProps.parse ts
    if p.disposalHelpers then return "iteratorDisposeMetadata"
    guard p.helpers
    return kind
  | ["iteratorObserver"] => do
    guard (headerOK header)
    if let .ok ts := IteratorObserver.lexAll body then
      if let some p := IteratorObserver.parse ts then
        if p.both then return "iteratorObserver"
    none
  | ["iteratorActuals"] => do
    guard (headerOK header)
    let .ok ts := IteratorActuals.lexAll body | none
    let p ← IteratorActuals.parse ts
    guard (p.check false)
    return kind
  | ["iteratorArrayMeta"] | ["iteratorArrayCtor"] => do
    guard (headerOK header)
    let .ok ts := IteratorArrayMeta.lexAll body | none
    let p ← IteratorArrayMeta.parse ts
    guard (if kind == "iteratorArrayMeta" then p.helpers else p.both)
    return kind
  | ["iteratorDetach"] => do
    guard (headerOK header)
    let .ok ts := IteratorDetach.lexAll body | none
    let p ← IteratorDetach.parse ts
    guard p.both
    return kind
  | ["iteratorResize"] => do
    guard (headerOK header)
    let .ok ts := IteratorResize.lexAll body | none
    let p ← IteratorResize.parse ts
    guard p.both
    return kind
  | ["iteratorResizeCallback"] => do
    guard (headerOK header)
    let .ok ts := IteratorResizeCallback.lexAll body | none
    let p ← IteratorResizeCallback.parse ts
    guard p.both
    return kind
  | ["iteratorAttempt"] => do
    guard (headerOK header)
    let .ok ts := IteratorAttempt.lexAll body | none
    let p ← IteratorAttempt.parse ts
    guard p.both
    return kind
  | ["iteratorStableArray"] => do
    guard (headerOK header)
    let .ok ts := IteratorStable.lexAll body | none
    let p ← IteratorStable.parse ts
    guard (IteratorStable.verify true p)
    return kind
  | ["iteratorStable"] => do
    guard (headerOK header)
    let .ok ts := IteratorStable.lexAll body | none
    let p ← IteratorStable.parse ts
    guard (IteratorStable.verify false p)
    return kind
  | ["asyncIteratorCopy"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorCopy.lexAll body | none
    let p ← AsyncIteratorCopy.parse ts
    guard (AsyncIteratorCopy.verify false p)
    return kind
  | ["asyncIteratorCopyValues"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorCopy.lexAll body | none
    let p ← AsyncIteratorCopy.parse ts
    guard (AsyncIteratorCopy.verify true p)
    return kind
  | ["asyncIteratorReject"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorReject.lexAll body | none
    let p ← AsyncIteratorReject.parse ts
    guard p.both
    return kind
  | ["asyncIteratorClose"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorClose.lexAll body | none
    let p ← AsyncIteratorClose.parse ts
    guard p.both
    return kind
  | ["asyncIteratorWait"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorWait.lexAll body | none
    let p ← AsyncIteratorWait.parse ts
    guard p.both
    return kind
  | ["asyncIteratorThenable"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorThenable.lexAll body | none
    let p ← AsyncIteratorThenable.parse ts
    guard (AsyncIteratorThenable.verify .standard p)
    return kind
  | ["asyncIteratorThenableValues"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorThenable.lexAll body | none
    let p ← AsyncIteratorThenable.parse ts
    guard (AsyncIteratorThenable.verify .values p)
    return kind
  | ["asyncIteratorFinally"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorThenable.lexAll body | none
    let p ← AsyncIteratorThenable.parse ts
    guard (AsyncIteratorThenable.verify .cleanup p)
    return kind
  | ["asyncIteratorMap"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorMap.lexAll body | none
    let p ← AsyncIteratorMap.parse ts
    guard (AsyncIteratorMap.verify .standard p)
    return kind
  | ["asyncIteratorMapCounter"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorMap.lexAll body | none
    let p ← AsyncIteratorMap.parse ts
    guard (AsyncIteratorMap.verify .counter p)
    return kind
  | ["asyncIteratorMapValues"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorMap.lexAll body | none
    let p ← AsyncIteratorMap.parse ts
    guard (AsyncIteratorMap.verify .values p)
    return kind
  | ["asyncIteratorConstruct"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorConstruct.lexAll body | none
    let p ← AsyncIteratorConstruct.parse ts
    guard (AsyncIteratorConstruct.verify false p)
    return kind
  | ["asyncIteratorConstructValues"] => do
    guard (headerOK header)
    let .ok ts := AsyncIteratorConstruct.lexAll body | none
    let p ← AsyncIteratorConstruct.parse ts
    guard (AsyncIteratorConstruct.verify true p)
    return kind
  | ["iteratorLocate"] => do
    guard (headerOK header)
    let .ok ts := IteratorLocate.lexAll body | none
    let p ← IteratorLocate.parse ts
    guard p.both
    return kind
  | ["iteratorRegrow"] => do
    guard (headerOK header)
    let .ok ts := IteratorRegrow.lexAll body | none
    let p ← IteratorRegrow.parse ts
    guard p.both
    return kind
  | ["iteratorCopy"] => do
    guard (headerOK header)
    if let .ok ts := IteratorCopy.lexAll body then
      if let some p := IteratorCopy.parse ts then
        if p.both then return kind
    if let .ok ts := IteratorMap.lexAll body then
      if let some p := IteratorMap.parse ts then
        if p.both then return "iteratorMap"
    if let .ok ts := IteratorBuild.lexAll body then
      if let some p := IteratorBuild.parse ts then
        if p.both then return "iteratorBuild"
    if let .ok ts := IteratorCells.lexAll body then
      if let some p := IteratorCells.parse ts then
        if p.both then return "iteratorCells"
    let .ok ts := IteratorMutate.lexAll body | none
    let p ← IteratorMutate.parse ts
    guard p.both
    return "iteratorMutate"
  | ["iteratorMapStrict"] | ["iteratorMapSloppy"] => do
    guard (headerOK header)
    let .ok ts := IteratorMap.lexAll body | none
    let p ← IteratorMap.parse ts
    guard (p.check (kind == "iteratorMapStrict"))
    return kind
  | ["iteratorBuildProperties"] => do
    guard (headerOK header)
    let .ok ts := IteratorBuild.lexAll body | none
    let p ← IteratorBuild.parse ts
    guard p.helpers
    return kind
  | ["iteratorCellsArray"] => do
    guard (headerOK header)
    let .ok ts := IteratorCells.lexAll body | none
    let p ← IteratorCells.parse ts
    guard p.helpers
    return kind
  | ["iteratorFind"] | ["iteratorFindStrict"] | ["iteratorFindSloppy"] => do
    guard (headerOK header)
    let .ok ts := IteratorFind.lexAll body | none
    let p ← IteratorFind.parse ts
    guard (if kind == "iteratorFind" then p.both else p.check (kind == "iteratorFindStrict"))
    return kind
  | ["iteratorBoolean"] | ["iteratorBooleanArray"] => do
    guard (headerOK header)
    let .ok ts := IteratorBoolean.lexAll body | none
    let p ← IteratorBoolean.parse ts
    guard (if kind == "iteratorBoolean" then p.both else p.helpers)
    return kind
  | ["iteratorMembers"] | ["iteratorMembersProperties"] => do
    guard (headerOK header)
    let .ok ts := IteratorMembers.lexAll body | none
    let p ← IteratorMembers.parse ts
    guard (if kind == "iteratorMembers" then p.both else p.helpers)
    return kind
  | ["iteratorAsyncMeta"] | ["iteratorAsyncCtor"] => do
    guard (headerOK header)
    let .ok ts := IteratorAsyncMeta.lexAll body | none
    let p ← IteratorAsyncMeta.parse ts
    guard (if kind == "iteratorAsyncCtor" then p.both else p.helpers)
    return kind
  | ["iteratorScope"] => do
    guard (headerOK header)
    let .ok ts := IteratorScope.lexAll body | none
    let p ← IteratorScope.parse ts
    guard p.both
    return kind
  | ["iteratorIndexed"] => do
    guard (headerOK header)
    if let .ok ts := IteratorReentry.lexAll body then
      if let some p := IteratorReentry.parse ts then
        if p.both then return "iteratorReentry"
    if let .ok ts := IteratorBuffer.lexAll body then
      if let some p := IteratorBuffer.parse ts then
        if p.both then return "iteratorBuffer"
    let .ok ts := IteratorIndexed.lexAll body | none
    let p ← IteratorIndexed.parse ts
    guard p.both
    return kind
  | ["iteratorPlan"] => do
    guard (headerOK header)
    if let .ok ts := IteratorConcatSteps.lexAll body then
      if let some p := IteratorConcatSteps.parse ts then
        if p.both then return "iteratorConcatSteps"
    if let .ok ts := IteratorConcatMeta.lexAll body then
      if let some p := IteratorConcatMeta.parse ts then
        if p.both then return "iteratorConcatShape"
    if let .ok ts := IteratorConcatArrays.lexAll body then
      if let some p := IteratorConcatArrays.parse ts then
        if p.both then return "iteratorConcatSequence"
    if let .ok ts := IteratorConcatOpen.lexAll body then
      if let some p := IteratorConcatOpen.parse ts then
        if p.both then return "iteratorConcatOpen"
    if let .ok ts := IteratorConcat.lexAll body then
      if let some p := IteratorConcat.parse ts then
        if p.both then return "iteratorConcat"
    if let .ok ts := IteratorLimit.lexAll body then
      if let some p := IteratorLimit.parse ts then
        if p.both then return "iteratorLimit"
    if let .ok ts := IteratorCounter.lexAll body then
      if let some p := IteratorCounter.parse ts then
        if p.both then return "iteratorCounter"
    if let .ok ts := IteratorNested.lexAll body then
      if let some p := IteratorNested.parse ts then
        if p.both then return "iteratorNested"
    if let .ok ts := IteratorFrom.lexAll body then
      if let some p := IteratorFrom.parse ts then
        if p.both then return "iteratorFrom"
    if let .ok ts := IteratorProps.lexAll body then
      if let some p := IteratorProps.parse ts then
        if p.disposal then return "iteratorDispose"
        if p.both then return "iteratorProps"
    if let .ok ts := IteratorShape.lexAll body then
      if let some p := IteratorShape.parse ts then
        if p.both then return "iteratorShape"
    if let .ok ts := IteratorAccess.lexAll body then
      if let some p := IteratorAccess.parse ts then
        if p.both then return "iteratorAccess"
    if let .ok ts := IteratorArguments.lexAll body then
      if let some p := IteratorArguments.parse ts then
        if p.both then return "iteratorArguments"
    if let .ok ts := IteratorStream.lexAll body then
      if let some p := IteratorStream.parse ts then
        if p.both then return "iteratorStream"
    if let .ok ts := IteratorTrace.lexAll body then
      if let some p := IteratorTrace.parse ts then
        if p.both then return "iteratorTrace"
    if let .ok ts := IteratorResume.lexAll body then
      if let some p := IteratorResume.parse ts then
        if p.both then return "iteratorResume"
    if let .ok ts := IteratorGuard.lexAll body then
      if let some p := IteratorGuard.parse ts then
        if p.both then return "iteratorGuard"
    let .ok ts := IteratorPlan.lexAll body | none
    let p ← IteratorPlan.parse ts
    guard p.both
    return kind
  | ["weakLife"] => do
    guard (headerOK header)
    let .ok ts := WeakLife.lexAll body | none
    let p ← WeakLife.parse ts
    guard p.both
    return kind
  | ["keyedRequestStrict"] => do
    guard (headerOK header)
    let .ok ts := KeyedRequest.lexAll body | none
    let p ← KeyedRequest.parse ts
    guard p.strictOnly
    return kind
  | ["keyedInsert"] | ["keyedInsertProperties"] | ["keyedInsertConstructors"] => do
    guard (headerOK header)
    if kind == "keyedInsert" then
      if let .ok ts := KeyedExtras.lexAll body then
        if let some p := KeyedExtras.parse ts then
          if p.both then return "keyedExtras"
          if p.dynamic then return "keyedExtrasDynamic"
      if let .ok ts := KeyedRequest.lexAll body then
        if let some p := KeyedRequest.parse ts then
          if p.both then return "keyedRequest"
    let .ok ts := KeyedInsert.lexAll body | none
    let p ← KeyedInsert.parse ts
    guard (if kind == "keyedInsertProperties" then p.helpers
      else if kind == "keyedInsertConstructors" then p.constructors else p.both)
    return kind
  | ["keyedShapeProperties"] => do
    guard (headerOK header && keyedShapePropertiesCandidate body)
    return kind
  | ["keyedShapeConstructors"] => do
    guard (headerOK header && keyedShapeConstructorsCandidate body)
    return kind
  | ["keyedAdderArray"] => do
    guard (headerOK header && keyedAdderArrayCandidate body)
    return kind
  | ["keyedCombineArray"] => do
    guard (headerOK header)
    if keyedLikeArrayCandidate body then return "keyedLikeArray"
    if keyedEffectsArrayCandidate body then return "keyedEffectsArray"
    guard (keyedCombineArrayCandidate body)
    return kind
  | ["keyedEachSloppy"] | ["keyedEachStrict"] => do
    guard (headerOK header)
    let .ok ts := KeyedEach.lexAll body | none
    let p ← KeyedEach.parse ts
    guard (if kind == "keyedEachStrict" then p.strictOnly else p.sloppy)
    return kind
  | "keyedBrand" :: _ :: _ => do
    guard (headerOK header)
    if keyedIteratorCandidate body then return "keyedIterator"
    if keyedEachCandidate body then return "keyedEach"
    if keyedRecordCandidate body then return "keyedRecord"
    if keyedCombineCandidate body then return "keyedCombine"
    if keyedLikeCandidate body then return "keyedLike"
    if keyedEffectsCandidate body then return "keyedEffects"
    if keyedConstructorCandidate body then return "keyedConstructor"
    -- Ordinary constructor scripts also satisfy the broader instrumented
    -- adder grammar. Prefer their existing table proof when both apply.
    if keyedTableCandidate body then return "keyedTable"
    if keyedAdderCandidate body then return "keyedAdder"
    if keyedShapeCandidate body then return "keyedShape"
    if keyedValidCandidate body then return "keyedValid"
    guard (keyedBrandCandidate body)
    return "keyedBrand"
  | "stringGuard" :: _ :: _ | "stringExotic" :: _ :: _ | "methodTraits" :: "stringGuard" :: _ :: _ => do
    guard (headerOK header)
    if let .ok ts := StringTrimBox.lexAll body then
      if let some p := StringTrimBox.parse ts then
        if StringTrimBox.check p then return "stringTrimBox"
    if let .ok ts := StringTrimJoin.lexAll body then
      if let some p := StringTrimJoin.parse ts then
        if StringTrimJoin.check p then return "stringTrimJoin"
    if let .ok ts := StringTrimTypes.lexAll body then
      if let some p := StringTrimTypes.parse ts then
        if StringTrimTypes.check p then return "stringTrimTypes"
    if let .ok ts := StringTrimCallable.lexAll body then
      if let some p := StringTrimCallable.parse ts then
        if StringTrimCallable.check p then return "stringTrimCallable"
    if let .ok ts := StringIteration.lexAll body then
      if let some p := StringIteration.parse ts then
        if StringIteration.check p then return "stringIteration"
    if let .ok ts := StringIterationError.lexAll body then
      if let some p := StringIterationError.parse ts then
        if StringIterationError.check p then return "stringIterationError"
    none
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
