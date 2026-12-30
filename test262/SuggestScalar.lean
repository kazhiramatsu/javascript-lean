import Test262ScalarConstructor
import Test262ScalarArgument
import Test262NumberSpelling
import Test262NumberHooks
import Test262NumberBoxed
import Test262MathGather
import Test262MathNaN
import Test262MathAngle
import Test262MathDual
import Test262MathRound
import Test262MathScalar
import Test262MathRandom
import Test262MathHalf
import Test262MathSum
import Test262MathSumIterator
import Test262MathSumClose
import Test262GlobalVisibility
import Test262GlobalPrimitive
import Test262GlobalIdentity
import Test262EvalBuiltin
import Test262ErrorRender
import Test262ErrorAbrupt
import Test262ErrorPrototype
import Test262ErrorIdentity
import Test262ErrorCause
import Test262ErrorSequence
import Test262AggregateFields
import Test262AggregateTarget
import Test262AggregateIter
import Test262DecoratorGroups
import Test262StackAccess
import Test262StackProbe
import Test262StackNative
import Test262StackGetter
import Test262StackGuard
import Test262StackData
import Test262StackBorrow
import Test262StackTable
import Test262StackProxy
import Test262MathSqrt
import Test262RelationalEffects
import Test262AdditionPrimitive
import Test262OperatorHooks
import Test262OperatorEval
import Test262OperatorBoxes
import Test262OperatorBoxesDynamic
import Test262OperatorClock
import Test262GroupedRef
import Test262AsyncLines
import Test262OperatorReference
import Test262ErmStack
import Test262ErmLocal
import Test262HarnessSelf
import Test262HarnessArray
import Test262HarnessProbe
import Test262ErmSync
import Test262ErmAdopt
import Test262HarnessRestore
import Test262ErmExceptions
import Test262HarnessVerify
import Test262ErmUse
import Test262HarnessMatrix
import Test262ErmCombined
import Test262AsyncSelf
import Test262HarnessDeep
import Test262HarnessCatch
import Test262HarnessProxy
import Test262HarnessTyped
import Test262HarnessRoster
import Test262HarnessColumns
import Test262HarnessFacts
import Test262HarnessDates
import Test262HarnessRelative
import Test262HarnessConstruct
import Test262HarnessGlobal
import Test262HarnessNative
import Test262SmCompile
import Test262SmEvalSyntax
import Test262SmGenerated
import Test262SmAwaitParams
import Test262SmAwaitArrow
import Test262SmAsyncConstruct
import Test262SmAsyncProperty
import Test262SmAsyncEscape
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["mathSum"] => do
    guard (headerOK header)
    let .ok ts := MathSum.lex body | none
    let p ← MathSum.parse ts
    guard (MathSum.approved p)
    return kind
  | ["mathSumIterator"] => do
    guard (headerOK header)
    let .ok ts := MathSumIterator.lex body | none
    let p ← MathSumIterator.parse ts
    guard (MathSumIterator.approved p)
    return kind
  | ["mathSumClose"] => do
    guard (headerOK header)
    let .ok ts := MathSumClose.lex body | none
    let p ← MathSumClose.parse ts
    guard (MathSumClose.approved p)
    return kind
  | ["scalarArgument"] => do
    guard (headerOK header)
    let .ok ts := ScalarArgument.lex body | none
    let p ← ScalarArgument.parse ts
    guard (ScalarArgument.approved p)
    return kind
  | ["numberSpelling"] => do
    guard (headerOK header)
    let .ok ts := NumberSpelling.lex body | none
    let p ← NumberSpelling.parse ts
    guard (NumberSpelling.approved p)
    return kind
  | ["numberHooks"] => do
    guard (headerOK header)
    let .ok ts := NumberHooks.lex body | none
    let p ← NumberHooks.parse ts
    guard (NumberHooks.approved p)
    return kind
  | ["numberBoxed"] => do
    guard (headerOK header)
    let .ok ts := NumberBoxed.lex body | none
    let p ← NumberBoxed.parse ts
    guard (NumberBoxed.approved p)
    return kind
  | ["mathGather"] => do
    guard (headerOK header)
    let .ok ts := MathGather.lex body | none
    let p ← MathGather.parse ts
    guard (MathGather.approved p)
    return kind
  | ["mathNaN"] => do
    guard (headerOK header)
    let .ok ts := MathNaN.lex body | none
    let p ← MathNaN.parse ts
    guard (MathNaN.approved p)
    return kind
  | ["mathAngle"] => do
    guard (headerOK header)
    let .ok ts := MathAngle.lex body | none
    let p ← MathAngle.parse ts
    guard (MathAngle.approved p)
    return kind
  | ["mathDual"] => do
    guard (headerOK header)
    let .ok ts := MathDual.lex body | none
    let p ← MathDual.parse ts
    guard (MathDual.approved p)
    return kind
  | ["mathRound"] => do
    guard (headerOK header)
    let .ok ts := MathRound.lex body | none
    let p ← MathRound.parse ts
    guard (MathRound.approved p)
    return kind
  | ["mathScalar"] => do
    guard (headerOK header)
    let .ok ts := MathScalar.lex body | none
    let p ← MathScalar.parse ts
    guard (MathScalar.approved p)
    return kind
  | ["mathRandom"] => do
    guard (headerOK header)
    let .ok ts := MathRandom.lex body | none
    let p ← MathRandom.parse ts
    guard (MathRandom.approved p)
    return kind
  | ["mathHalf"] => do
    guard (headerOK header)
    let .ok ts := MathHalf.lex body | none
    let p ← MathHalf.parse ts
    guard (MathHalf.approved p)
    return kind
  | ["globalVisibility"] => do
    guard (headerOK header)
    let .ok ts := GlobalVisibility.lex body | none
    let p ← GlobalVisibility.parse ts
    guard (GlobalVisibility.approved false p)
    return kind
  | ["globalVisibilityEval"] => do
    guard (headerOK header)
    let .ok ts := GlobalVisibility.lex body | none
    let p ← GlobalVisibility.parse ts
    guard (GlobalVisibility.approved true p)
    return kind
  | ["globalPrimitive"] => do
    guard (headerOK header)
    let .ok ts := GlobalPrimitive.lex body | none
    let p ← GlobalPrimitive.parse ts
    guard (GlobalPrimitive.approved .both p)
    return kind
  | ["globalPrimitiveSloppy"] => do
    guard (headerOK header)
    let .ok ts := GlobalPrimitive.lex body | none
    let p ← GlobalPrimitive.parse ts
    guard (GlobalPrimitive.approved .sloppy p)
    return kind
  | ["globalPrimitiveStrict"] => do
    guard (headerOK header)
    let .ok ts := GlobalPrimitive.lex body | none
    let p ← GlobalPrimitive.parse ts
    guard (GlobalPrimitive.approved .strict p)
    return kind
  | ["globalPrimitiveEval"] => do
    guard (headerOK header)
    let .ok ts := GlobalPrimitive.lex body | none
    let p ← GlobalPrimitive.parse ts
    guard (GlobalPrimitive.approved .direct p)
    return kind
  | ["globalIdentity"] => do
    guard (headerOK header)
    let .ok ts := GlobalIdentity.lex body | none
    let p ← GlobalIdentity.parse ts
    guard (GlobalIdentity.approved false p)
    return kind
  | ["globalIdentityStrict"] => do
    guard (headerOK header)
    let .ok ts := GlobalIdentity.lex body | none
    let p ← GlobalIdentity.parse ts
    guard (GlobalIdentity.approved true p)
    return kind
  | ["evalBuiltin"] => do
    guard (headerOK header)
    let .ok ts := EvalBuiltin.lex body | none
    let p ← EvalBuiltin.parse ts
    guard (EvalBuiltin.approved .ordinary p)
    return kind
  | ["evalBuiltinProperty"] => do
    guard (headerOK header)
    let .ok ts := EvalBuiltin.lex body | none
    let p ← EvalBuiltin.parse ts
    guard (EvalBuiltin.approved .helper p)
    return kind
  | ["evalBuiltinPrivate"] => do
    guard (headerOK header)
    let .ok ts := EvalBuiltin.lex body | none
    let p ← EvalBuiltin.parse ts
    guard (EvalBuiltin.approved .direct p)
    return kind
  | ["errorRender"] => do
    guard (headerOK header)
    let .ok ts := ErrorRender.lex body | none
    let p ← ErrorRender.parse ts
    guard (ErrorRender.approved p)
    return kind
  | ["errorAbrupt"] => do
    guard (headerOK header)
    let .ok ts := ErrorAbrupt.lex body | none
    let p ← ErrorAbrupt.parse ts
    guard (ErrorAbrupt.approved p)
    return kind
  | ["errorPrototype"] => do
    guard (headerOK header)
    let .ok ts := ErrorPrototype.lex body | none
    let p ← ErrorPrototype.parse ts
    guard (ErrorPrototype.approved false p)
    return kind
  | ["errorPrototypeProperty"] => do
    guard (headerOK header)
    let .ok ts := ErrorPrototype.lex body | none
    let p ← ErrorPrototype.parse ts
    guard (ErrorPrototype.approved true p)
    return kind
  | ["errorIdentity"] => do
    guard (headerOK header)
    let .ok ts := ErrorIdentity.lex body | none
    let p ← ErrorIdentity.parse ts
    guard (ErrorIdentity.approved .base p)
    return kind
  | ["errorIdentityConstructor"] => do
    guard (headerOK header)
    let .ok ts := ErrorIdentity.lex body | none
    let p ← ErrorIdentity.parse ts
    guard (ErrorIdentity.approved .ctor p)
    return kind
  | ["errorIdentityCross"] => do
    guard (headerOK header)
    let .ok ts := ErrorIdentity.lex body | none
    let p ← ErrorIdentity.parse ts
    guard (ErrorIdentity.approved .cross p)
    return kind
  | ["errorIdentityDynamic"] => do
    guard (headerOK header)
    let .ok ts := ErrorIdentity.lex body | none
    let p ← ErrorIdentity.parse ts
    guard (ErrorIdentity.approved .dynamic p)
    return kind
  | ["errorCause"] => do
    guard (headerOK header)
    let .ok ts := ErrorCause.lex body | none
    let p ← ErrorCause.parse ts
    guard (ErrorCause.approved false p)
    return kind
  | ["errorCauseNative"] => do
    guard (headerOK header)
    let .ok ts := ErrorCause.lex body | none
    let p ← ErrorCause.parse ts
    guard (ErrorCause.approved true p)
    return kind
  | ["errorSequence"] => do
    guard (headerOK header)
    let .ok ts := ErrorSequence.lex body | none
    let p ← ErrorSequence.parse ts
    guard (ErrorSequence.approved false p)
    return kind
  | ["errorSequenceArray"] => do
    guard (headerOK header)
    let .ok ts := ErrorSequence.lex body | none
    let p ← ErrorSequence.parse ts
    guard (ErrorSequence.approved true p)
    return kind
  | ["aggregateFields"] => do
    guard (headerOK header)
    let .ok ts := AggregateFields.lex body | none
    let p ← AggregateFields.parse ts
    guard (AggregateFields.approved false p)
    return kind
  | ["aggregateFieldsProperty"] => do
    guard (headerOK header)
    let .ok ts := AggregateFields.lex body | none
    let p ← AggregateFields.parse ts
    guard (AggregateFields.approved true p)
    return kind
  | ["aggregateTarget"] => do
    guard (headerOK header)
    let .ok ts := AggregateTarget.lex body | none
    let p ← AggregateTarget.parse ts
    guard (AggregateTarget.approved false p)
    return kind
  | ["aggregateTargetEval"] => do
    guard (headerOK header)
    let .ok ts := AggregateTarget.lex body | none
    let p ← AggregateTarget.parse ts
    guard (AggregateTarget.approved true p)
    return kind
  | ["aggregateIter"] => do
    guard (headerOK header)
    let .ok ts := AggregateIter.lex body | none
    let p ← AggregateIter.parse ts
    guard (AggregateIter.approved .failures p)
    return kind
  | ["aggregateIterArray"] => do
    guard (headerOK header)
    let .ok ts := AggregateIter.lex body | none
    let p ← AggregateIter.parse ts
    guard (AggregateIter.approved .array p)
    return kind
  | ["aggregateIterOrder"] => do
    guard (headerOK header)
    let .ok ts := AggregateIter.lex body | none
    let p ← AggregateIter.parse ts
    guard (AggregateIter.approved .order p)
    return kind
  | ["decoratorGroup"] => do
    guard (headerOK header)
    let .ok ts := DecoratorGroups.lex body | none
    let p ← DecoratorGroups.parse ts
    guard (DecoratorGroups.approved .group p)
    return kind
  | ["decoratorElement"] => do
    guard (headerOK header)
    let .ok ts := DecoratorGroups.lex body | none
    let p ← DecoratorGroups.parse ts
    guard (DecoratorGroups.approved .element p)
    return kind
  | ["decoratorPrivate"] => do
    guard (headerOK header)
    let .ok ts := DecoratorGroups.lex body | none
    let p ← DecoratorGroups.parse ts
    guard (DecoratorGroups.approved .nested p)
    return kind
  | ["decoratorAccessor"] => do
    guard (headerOK header)
    let .ok ts := DecoratorGroups.lex body | none
    let p ← DecoratorGroups.parse ts
    guard (DecoratorGroups.approved .accessor p)
    return kind
  | ["stackAccessGet"] => do
    guard (headerOK header)
    let .ok ts := StackAccess.lex body | none
    let p ← StackAccess.parse ts
    guard (StackAccess.approved StackAccess.Mode.get p)
    return kind
  | ["stackAccessGetCtor"] => do
    guard (headerOK header)
    let .ok ts := StackAccess.lex body | none
    let p ← StackAccess.parse ts
    guard (StackAccess.approved StackAccess.Mode.getCtor p)
    return kind
  | ["stackAccessSet"] => do
    guard (headerOK header)
    let .ok ts := StackAccess.lex body | none
    let p ← StackAccess.parse ts
    guard (StackAccess.approved StackAccess.Mode.set p)
    return kind
  | ["stackAccessSetCtor"] => do
    guard (headerOK header)
    let .ok ts := StackAccess.lex body | none
    let p ← StackAccess.parse ts
    guard (StackAccess.approved StackAccess.Mode.setCtor p)
    return kind
  | ["stackAccessOwn"] => do
    guard (headerOK header)
    let .ok ts := StackProbe.lex body | none
    let p ← StackProbe.parse ts
    guard (StackProbe.approved StackProbe.Mode.own p)
    return kind
  | ["stackAccessNames"] => do
    guard (headerOK header)
    let .ok ts := StackProbe.lex body | none
    let p ← StackProbe.parse ts
    guard (StackProbe.approved StackProbe.Mode.names p)
    return kind
  | ["stackAccessProperty"] => do
    guard (headerOK header)
    let .ok ts := StackProbe.lex body | none
    let p ← StackProbe.parse ts
    guard (StackProbe.approved StackProbe.Mode.property p)
    return kind
  | ["stackAccessNative"] => do
    guard (headerOK header)
    let .ok ts := StackNative.lex body | none
    let p ← StackNative.parse ts
    guard (StackNative.approved true p)
    return kind
  | ["stackAccessForeign"] => do
    guard (headerOK header)
    let .ok ts := StackGetter.lex body | none
    let p ← StackGetter.parse ts
    guard (StackGetter.approved StackGetter.Mode.foreign p)
    return kind
  | ["stackAccessPlain"] => do
    guard (headerOK header)
    let .ok ts := StackGetter.lex body | none
    let p ← StackGetter.parse ts
    guard (StackGetter.approved StackGetter.Mode.plain p)
    return kind
  | ["stackAccessProxy"] => do
    guard (headerOK header)
    let .ok ts := StackGetter.lex body | none
    let p ← StackGetter.parse ts
    guard (StackGetter.approved StackGetter.Mode.proxy p)
    return kind
  | ["stackAccessGuard"] => do
    guard (headerOK header)
    let .ok ts := StackGuard.lex body | none
    let p ← StackGuard.parse ts
    guard (StackGuard.approved true p)
    return kind
  | ["stackAccessData"] => do
    guard (headerOK header)
    let .ok ts := StackData.lex body | none
    let p ← StackData.parse ts
    guard (StackData.approved true p)
    return kind
  | ["stackAccessOther"] => do
    guard (headerOK header)
    let .ok ts := StackData.lex body | none
    let p ← StackData.parse ts
    guard (StackData.approved false p)
    return kind
  | ["stackAccessBorrow"] => do
    guard (headerOK header)
    let .ok ts := StackBorrow.lex body | none
    let p ← StackBorrow.parse ts
    guard (StackBorrow.approved StackBorrow.Mode.cross p)
    return kind
  | ["stackAccessDelete"] => do
    guard (headerOK header)
    let .ok ts := StackBorrow.lex body | none
    let p ← StackBorrow.parse ts
    guard (StackBorrow.approved StackBorrow.Mode.delete p)
    return kind
  | ["stackAccessAssign"] => do
    guard (headerOK header)
    let .ok ts := StackBorrow.lex body | none
    let p ← StackBorrow.parse ts
    guard (StackBorrow.approved StackBorrow.Mode.assign p)
    return kind
  | ["stackAccessTable"] => do
    guard (headerOK header)
    let .ok ts := StackTable.lex body | none
    let p ← StackTable.parse ts
    guard (StackTable.approved true p)
    return kind
  | ["stackAccessFailure"] => do
    guard (headerOK header)
    let .ok ts := StackProxy.lex body | none
    let p ← StackProxy.parse ts
    guard (StackProxy.approved StackProxy.Mode.errors p)
    return kind
  | ["stackAccessAround"] => do
    guard (headerOK header)
    let .ok ts := StackProxy.lex body | none
    let p ← StackProxy.parse ts
    guard (StackProxy.approved StackProxy.Mode.around p)
    return kind
  | ["stackAccessPair"] => do
    guard (headerOK header)
    let .ok ts := StackProxy.lex body | none
    let p ← StackProxy.parse ts
    guard (StackProxy.approved StackProxy.Mode.pair p)
    return kind
  | ["mathSqrt"] => do
    guard (headerOK header)
    let .ok ts := MathSqrt.lex body | none
    let p ← MathSqrt.parse ts
    guard (MathSqrt.approved p)
    return kind
  | ["scalarConstructor"] => do
    guard (headerOK header)
    let .ok ts := ScalarConstructor.lex body | none
    let p ← ScalarConstructor.parse ts
    guard (ScalarConstructor.approved .bare p)
    return kind
  | ["scalarConstructorProbe"] => do
    guard (headerOK header)
    let .ok ts := ScalarConstructor.lex body | none
    let p ← ScalarConstructor.parse ts
    guard (ScalarConstructor.approved .helper p)
    return kind
  | ["scalarConstructorStrict"] => do
    guard (headerOK header)
    let .ok ts := ScalarConstructor.lex body | none
    let p ← ScalarConstructor.parse ts
    guard (ScalarConstructor.approved .strictHelper p)
    return kind
  | ["relationalEffects"] => do
    guard (headerOK header)
    let .ok ts := RelationalEffects.lex body | none
    let p ← RelationalEffects.parse ts
    guard (RelationalEffects.approved p)
    return kind
  | ["additionPrimitive"] => do
    guard (headerOK header)
    let .ok ts := AdditionPrimitive.lex body | none
    let p ← AdditionPrimitive.parse ts
    guard (AdditionPrimitive.approved p)
    return kind
  | ["operatorHooks"] => do
    guard (headerOK header)
    let .ok ts := OperatorHooks.lex body | none
    let p ← OperatorHooks.parse ts
    guard (OperatorHooks.approved p)
    return kind
  | ["operatorEval"] => do
    guard (headerOK header)
    let .ok ts := OperatorEval.lex body | none
    let p ← OperatorEval.parse ts
    guard (OperatorEval.approved p)
    return kind
  | ["operatorBoxes"] => do
    guard (headerOK header)
    let .ok ts := OperatorBoxes.lex body | none
    let p ← OperatorBoxes.parse ts
    guard (OperatorBoxes.approved p)
    return kind
  | ["operatorBoxesDynamic"] => do
    guard (headerOK header)
    let .ok ts := OperatorBoxesDynamic.lex body | none
    let p ← OperatorBoxesDynamic.parse ts
    guard (OperatorBoxesDynamic.approved p)
    return kind
  | ["operatorClock"] => do
    guard (headerOK header)
    let .ok ts := OperatorClock.lex body | none
    let p ← OperatorClock.parse ts
    guard (OperatorClock.approved p)
    return kind
  | ["groupedRef"] => do
    guard (headerOK header)
    let .ok ts := GroupedRef.lex body | none
    let p ← GroupedRef.parse ts
    guard (GroupedRef.both p)
    return kind
  | ["groupedRefSloppy"] => do
    guard (headerOK header)
    let .ok ts := GroupedRef.lex body | none
    let p ← GroupedRef.parse ts
    guard (GroupedRef.onlySloppy p)
    return kind
  | ["lineKeyword"] => do
    guard (headerOK header)
    let .ok ts := AsyncLines.lex body | none
    let p ← AsyncLines.parse ts
    guard (AsyncLines.approved false p)
    return kind
  | ["lineKeywordIntrinsic"] => do
    guard (headerOK header)
    let .ok ts := AsyncLines.lex body | none
    let p ← AsyncLines.parse ts
    guard (AsyncLines.approved true p)
    return kind
  | ["operatorReference"] => do
    guard (headerOK header)
    let .ok ts := OperatorReference.lex body | none
    let p ← OperatorReference.parse ts
    guard (OperatorReference.approved p)
    return kind
  | ["ermStack"] => do
    guard (headerOK header)
    let .ok ts := ErmStack.lex body | none
    let p ← ErmStack.parse ts
    guard (ErmStack.approved p)
    return kind
  | ["ermLocal"] => do
    guard (headerOK header)
    let .ok ts := ErmLocal.lex body | none
    let p ← ErmLocal.parse ts
    guard (ErmLocal.approved false p)
    return kind
  | ["ermLocalCompare"] => do
    guard (headerOK header)
    let .ok ts := ErmLocal.lex body | none
    let p ← ErmLocal.parse ts
    guard (ErmLocal.approved true p)
    return kind
  | ["harnessSelf"] => do
    guard (headerOK header)
    let .ok ts := HarnessSelf.lex body | none
    let p ← HarnessSelf.parse ts
    guard (HarnessSelf.approved p)
    return kind
  | ["harnessArray"] => do
    guard (headerOK header)
    let .ok ts := HarnessArray.lex body | none
    let p ← HarnessArray.parse ts
    guard (HarnessArray.approved p)
    return kind
  | ["harnessProbe"] => do
    guard (headerOK header)
    let .ok ts := HarnessProbe.lex body | none
    let p ← HarnessProbe.parse ts
    guard (HarnessProbe.approved p)
    return kind
  | ["ermSync"] => do
    guard (headerOK header)
    let .ok ts := ErmSync.lex body | none
    let p ← ErmSync.parse ts
    guard (ErmSync.approved p)
    return kind
  | ["ermAdopt"] => do
    guard (headerOK header)
    let .ok ts := ErmAdopt.lex body | none
    let p ← ErmAdopt.parse ts
    guard (ErmAdopt.approved p)
    return kind
  | ["harnessRestore"] => do
    guard (headerOK header)
    let .ok ts := HarnessRestore.lex body | none
    let p ← HarnessRestore.parse ts
    guard (HarnessRestore.approved p)
    return kind
  | ["ermExceptions"] => do
    guard (headerOK header)
    let .ok ts := ErmExceptions.lex body | none
    let p ← ErmExceptions.parse ts
    guard (ErmExceptions.approved p)
    return kind
  | ["harnessVerify"] => do
    guard (headerOK header)
    let .ok ts := HarnessVerify.lex body | none
    let p ← HarnessVerify.parse ts
    guard (HarnessVerify.approved p)
    return kind
  | ["ermUse"] => do
    guard (headerOK header)
    let .ok ts := ErmUse.lex body | none
    let p ← ErmUse.parse ts
    guard (ErmUse.approved p)
    return kind
  | ["harnessMatrix"] => do
    guard (headerOK header)
    let .ok ts := HarnessMatrix.lex body | none
    let p ← HarnessMatrix.parse ts
    guard (HarnessMatrix.approved p)
    return kind
  | ["ermCombined"] => do
    guard (headerOK header)
    let .ok ts := ErmCombined.lex body | none
    let p ← ErmCombined.parse ts
    guard (ErmCombined.approved p)
    return kind
  | ["harnessAsyncSelf"] => do
    guard (headerOK header)
    let .ok ts := AsyncSelf.lex body | none
    let p ← AsyncSelf.parse ts
    guard (AsyncSelf.approved p)
    return kind
  | ["harnessAsyncSelfArray"] => do
    guard (headerOK header)
    let .ok ts := AsyncSelf.lex body | none
    let p ← AsyncSelf.parse ts
    guard (AsyncSelf.approved p)
    return kind
  | ["harnessDeep"] => do
    guard (headerOK header)
    let .ok ts := HarnessDeep.lex body | none
    let p ← HarnessDeep.parse ts
    guard (HarnessDeep.approved p)
    return kind
  | ["harnessCatchDetach"] => do
    guard (headerOK header)
    let .ok ts := HarnessCatch.lex body | none
    let p ← HarnessCatch.parse ts
    guard (HarnessCatch.approved .detach p)
    return kind
  | ["harnessCatchMissing"] => do
    guard (headerOK header)
    let .ok ts := HarnessCatch.lex body | none
    let p ← HarnessCatch.parse ts
    guard (HarnessCatch.approved .missing p)
    return kind
  | ["harnessCatchOrder"] => do
    guard (headerOK header)
    let .ok ts := HarnessCatch.lex body | none
    let p ← HarnessCatch.parse ts
    guard (HarnessCatch.approved .order p)
    return kind
  | ["harnessCatchTyped"] => do
    guard (headerOK header)
    let .ok ts := HarnessCatch.lex body | none
    let p ← HarnessCatch.parse ts
    guard (HarnessCatch.approved .typed p)
    return kind
  | ["harnessProxy"] => do
    guard (headerOK header)
    let .ok ts := HarnessProxy.lex body | none
    let p ← HarnessProxy.parse ts
    guard (HarnessProxy.approved p)
    return kind
  | ["harnessTyped"] => do
    guard (headerOK header)
    let .ok ts := HarnessTyped.lex body | none
    let p ← HarnessTyped.parse ts
    guard (HarnessTyped.approved p)
    return kind
  | ["harnessRoster"] => do
    guard (headerOK header)
    let .ok ts := HarnessRoster.lex body | none
    let p ← HarnessRoster.parse ts
    guard (HarnessRoster.approved p)
    return kind
  | ["harnessColumns"] => do
    guard (headerOK header)
    let .ok ts := HarnessColumns.lex body | none
    let p ← HarnessColumns.parse ts
    guard (HarnessColumns.approved p)
    return kind
  | ["harnessFactsHex"] => do
    guard (headerOK header)
    let .ok ts := HarnessFacts.lex body | none
    let p ← HarnessFacts.parse ts
    guard (HarnessFacts.approved .hex p)
    return kind
  | ["harnessFactsNaN"] => do
    guard (headerOK header)
    let .ok ts := HarnessFacts.lex body | none
    let p ← HarnessFacts.parse ts
    guard (HarnessFacts.approved .nans p)
    return kind
  | ["harnessFactsLimit"] => do
    guard (headerOK header)
    let .ok ts := HarnessFacts.lex body | none
    let p ← HarnessFacts.parse ts
    guard (HarnessFacts.approved .limit p)
    return kind
  | ["harnessFactsLocale"] => do
    guard (headerOK header)
    let .ok ts := HarnessFacts.lex body | none
    let p ← HarnessFacts.parse ts
    guard (HarnessFacts.approved .locale p)
    return kind
  | ["harnessDates"] => do
    guard (headerOK header)
    let .ok ts := HarnessDates.lex body | none
    let p ← HarnessDates.parse ts
    guard (HarnessDates.approved p)
    return kind
  | ["harnessRelative"] => do
    guard (headerOK header)
    let .ok ts := HarnessRelative.lex body | none
    let p ← HarnessRelative.parse ts
    guard (HarnessRelative.approved p)
    return kind
  | ["harnessConstruct"] => do
    guard (headerOK header)
    let .ok ts := HarnessConstruct.lex body | none
    let p ← HarnessConstruct.parse ts
    guard (HarnessConstruct.approved p)
    return kind
  | ["harnessGlobalThis"] => do
    guard (headerOK header)
    let .ok ts := HarnessGlobal.lex body | none
    let p ← HarnessGlobal.parse ts
    guard (HarnessGlobal.approved .thisObject p)
    return kind
  | ["harnessGlobalIntrinsic"] => do
    guard (headerOK header)
    let .ok ts := HarnessGlobal.lex body | none
    let p ← HarnessGlobal.parse ts
    guard (HarnessGlobal.approved .intrinsic p)
    return kind
  | ["harnessNative"] => do
    guard (headerOK header)
    let .ok ts := HarnessNative.lex body | none
    let p ← HarnessNative.parse ts
    guard (HarnessNative.approved p)
    return kind
  | ["smCompile"] => do
    guard (headerOK header)
    let .ok ts := SmCompile.lex body | none
    let p ← SmCompile.parse ts
    guard (SmCompile.approved p)
    return kind
  | ["smEvalSyntax"] => do
    guard (headerOK header)
    let .ok ts := SmEvalSyntax.lex body | none
    let p ← SmEvalSyntax.parse ts
    guard (SmEvalSyntax.approved p)
    return kind
  | ["smGenerated"] => do
    guard (headerOK header)
    let .ok ts := SmGenerated.lex body | none
    let p ← SmGenerated.parse ts
    guard (SmGenerated.approved .ordinary p)
    return kind
  | ["smGeneratedSloppy"] => do
    guard (headerOK header)
    let .ok ts := SmGenerated.lex body | none
    let p ← SmGenerated.parse ts
    guard (SmGenerated.approved .generator p)
    return kind
  | ["smAwaitParams"] => do
    guard (headerOK header)
    let .ok ts := SmAwaitParams.lex body | none
    let p ← SmAwaitParams.parse ts
    guard (SmAwaitParams.approved p)
    return kind
  | ["smAwaitArrow"] => do
    guard (headerOK header)
    let .ok ts := SmAwaitArrow.lex body | none
    let p ← SmAwaitArrow.parse ts
    guard (SmAwaitArrow.approved p)
    return kind
  | ["smAsyncConstruct"] => do
    guard (headerOK header)
    let .ok ts := SmAsyncConstruct.lex body | none
    let p ← SmAsyncConstruct.parse ts
    guard (SmAsyncConstruct.approved p)
    return kind
  | ["smAsyncProperty"] => do
    guard (headerOK header)
    let .ok ts := SmAsyncProperty.lex body | none
    let p ← SmAsyncProperty.parse ts
    guard (SmAsyncProperty.approved p)
    return kind
  | ["smAsyncEscape"] => do
    guard (headerOK header)
    let .ok ts := SmAsyncEscape.lex body | none
    let p ← SmAsyncEscape.parse ts
    guard (SmAsyncEscape.approved p)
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
