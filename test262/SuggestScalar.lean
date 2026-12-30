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
import Test262WhiteScript
import Test262Directive
import Test262DirectiveWrite
import Test262DirectiveEval
import Test262LanguageWords
import Test262WordTable
import Test262IdentifierProps
import Test262LineBreaks
import Test262CommentBinding
import Test262LineEval
import Test262HashbangScript
import Test262HashbangEval
import Test262HashbangFunction
import Test262CommentUnits
import Test262GlobalTop
import Test262GlobalLayer
import Test262GlobalBridge
import Test262GlobalSelected
import Test262GlobalHelper
import Test262IdentifierWalk
import Test262IdentifierRead
import Test262CallTarget
import Test262TargetLines
import Test262TargetSuper
import Test262AsyncTargetUnary
import Test262RestArguments
import Test262RestCapture
import Test262RestSubclass
import Test262FormalPatterns
import Test262AwaitName
import Test262AwaitReaction
import Test262AwaitOrder
import Test262DerivedThis
import Test262DerivedReturn
import Test262AsyncClassSuper
import Test262ClassInnerName
import Test262ClassEntry
import Test262CallerPolicy
import Test262ClassPoison
import Test262ClassLabels
import Test262ClassCaptureArgs
import Test262ClassForwardArgs
import Test262SimpleFormal
import Test262SimpleFormalEval
import Test262ImmediateCalls
import Test262ScriptReceiver
import Test262AnnexEscape
import Test262AnnexEscapeScalar
import Test262AnnexEscapeSurface
import Test262AnnexEscapeHooks
import Test262TailPosition
import Test262RelationalEffects
import Test262AdditionPrimitive
import Test262OperatorHooks
import Test262OperatorEval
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
  | ["tailPositionStrict"] => do
    guard (headerOK header)
    let .ok ts := TailPosition.lex body | none
    let p ← TailPosition.parse ts
    guard (TailPosition.succeeds true p)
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
  | ["whiteScript"] => do
    guard (headerOK header)
    let .ok ts := WhiteScript.lex body | none
    let p ← WhiteScript.parse ts
    guard (WhiteScript.approved false p)
    return kind
  | ["whiteScriptEval"] => do
    guard (headerOK header)
    let .ok ts := WhiteScript.lex body | none
    let p ← WhiteScript.parse ts
    guard (WhiteScript.approved true p)
    return kind
  | ["directive"] => do
    guard (headerOK header)
    let .ok ts := Directive.lex body | none
    let p ← Directive.parse ts
    guard (Directive.approved p)
    return kind
  | ["directiveWrite"] => do
    guard (headerOK header)
    let .ok ts := DirectiveWrite.lex body | none
    let p ← DirectiveWrite.parse ts
    guard (DirectiveWrite.approved p)
    return kind
  | ["directiveEval"] => do
    guard (headerOK header)
    let .ok ts := DirectiveEval.lex body | none
    let p ← DirectiveEval.parse ts
    guard (DirectiveEval.approved p)
    return kind
  | ["languageWords"] => do
    guard (headerOK header)
    let .ok ts := LanguageWords.lex body | none
    let p ← LanguageWords.parse ts
    guard (LanguageWords.approved false p)
    return kind
  | ["languageWordsSloppy"] => do
    guard (headerOK header)
    let .ok ts := LanguageWords.lex body | none
    let p ← LanguageWords.parse ts
    guard (LanguageWords.approved true p)
    return kind
  | ["wordTable"] => do
    guard (headerOK header)
    let .ok ts := WordTable.lex body | none
    let p ← WordTable.parse ts
    guard (WordTable.approved p)
    return kind
  | ["identifierProps"] => do
    guard (headerOK header)
    let .ok ts := IdentifierProps.lex body | none
    let p ← IdentifierProps.parse ts
    guard (IdentifierProps.approved p)
    return kind
  | ["lineBreaks"] => do
    guard (headerOK header)
    let .ok ts := LineBreaks.lex body | none
    let p ← LineBreaks.parse ts
    guard (LineBreaks.approved p)
    return kind
  | ["commentBinding"] => do
    guard (headerOK header)
    let .ok ts := CommentBinding.lex body | none
    let p ← CommentBinding.parse ts
    guard (CommentBinding.approved p)
    return kind
  | ["lineEval"] => do
    guard (headerOK header)
    let .ok ts := LineEval.lex body | none
    let p ← LineEval.parse ts
    guard (LineEval.approved p)
    return kind
  | ["hashbangScript"] => do
    guard (header == "")
    let .ok ts := HashbangScript.lex body | none
    let p ← HashbangScript.parse ts
    guard (HashbangScript.approved p)
    return kind
  | ["hashbangEval"] => do
    guard (headerOK header)
    let .ok ts := HashbangEval.lex body | none
    let p ← HashbangEval.parse ts
    guard (HashbangEval.approved p)
    return kind
  | ["hashbangFunction"] => do
    guard (headerOK header)
    let .ok ts := HashbangFunction.lex body | none
    let p ← HashbangFunction.parse ts
    guard (HashbangFunction.approved p)
    return kind
  | ["commentUnits"] => do
    guard (headerOK header)
    let .ok ts := CommentUnits.lex body | none
    let p ← CommentUnits.parse ts
    guard (CommentUnits.approved p)
    return kind
  | ["commentUnitsHex"] => do
    guard (headerOK header)
    let .ok ts := CommentUnits.lex body | none
    let p ← CommentUnits.parse ts
    guard (CommentUnits.approved p)
    return kind
  | ["globalTop"] => do
    guard (headerOK header)
    let .ok ts := GlobalTop.lex body | none
    let p ← GlobalTop.parse ts
    guard (GlobalTop.approved none p)
    return kind
  | ["globalTopSloppy"] => do
    guard (headerOK header)
    let .ok ts := GlobalTop.lex body | none
    let p ← GlobalTop.parse ts
    guard (GlobalTop.approved (some false) p)
    return kind
  | ["globalTopStrict"] => do
    guard (headerOK header)
    let .ok ts := GlobalTop.lex body | none
    let p ← GlobalTop.parse ts
    guard (GlobalTop.approved (some true) p)
    return kind
  | ["globalLayer"] => do
    guard (headerOK header)
    let .ok ts := GlobalLayer.lex body | none
    let p ← GlobalLayer.parse ts
    guard (GlobalLayer.approved none p)
    return kind
  | ["globalLayerSloppy"] => do
    guard (headerOK header)
    let .ok ts := GlobalLayer.lex body | none
    let p ← GlobalLayer.parse ts
    guard (GlobalLayer.approved (some false) p)
    return kind
  | ["globalBridge"] => do
    guard (headerOK header)
    let .ok ts := GlobalBridge.lex body | none
    let p ← GlobalBridge.parse ts
    guard (GlobalBridge.approved p)
    return kind
  | ["globalSelected"] => do
    guard (headerOK header)
    let .ok ts := GlobalSelected.lex body | none
    let p ← GlobalSelected.parse ts
    guard (GlobalSelected.approved false p)
    return kind
  | ["globalSelectedEval"] => do
    guard (headerOK header)
    let .ok ts := GlobalSelected.lex body | none
    let p ← GlobalSelected.parse ts
    guard (GlobalSelected.approved true p)
    return kind
  | ["globalHelper"] => do
    guard (headerOK header)
    let .ok ts := GlobalHelper.lex body | none
    let p ← GlobalHelper.parse ts
    guard (GlobalHelper.approved p)
    return kind
  | ["identifierWalk"] => do
    guard (headerOK header)
    let .ok ts := IdentifierWalk.lex body | none
    let p ← IdentifierWalk.parse ts
    guard (IdentifierWalk.approved none p)
    return kind
  | ["identifierWalkSloppy"] => do
    guard (headerOK header)
    let .ok ts := IdentifierWalk.lex body | none
    let p ← IdentifierWalk.parse ts
    guard (IdentifierWalk.approved (some false) p)
    return kind
  | ["identifierRead"] => do
    guard (headerOK header)
    let .ok ts := IdentifierRead.lex body | none
    let p ← IdentifierRead.parse ts
    guard (IdentifierRead.approved p)
    return kind
  | ["callTarget"] => do
    guard (headerOK header)
    let .ok ts := CallTarget.lex body | none
    let p ← CallTarget.parse ts
    guard (CallTarget.approved p)
    return kind
  | ["targetLines"] => do
    guard (headerOK header)
    let .ok ts := TargetLines.lex body | none
    let p ← TargetLines.parse ts
    guard (TargetLines.approved p)
    return kind
  | ["targetSuper"] => do
    guard (headerOK header)
    let .ok ts := TargetSuper.lex body | none
    let p ← TargetSuper.parse ts
    guard (TargetSuper.approved p)
    return kind
  | ["asyncTargetUnary"] => do
    guard (headerOK header)
    let .ok ts := AsyncTargetUnary.lex body | none
    let p ← AsyncTargetUnary.parse ts
    guard (AsyncTargetUnary.approved p)
    return kind
  | ["restArguments"] => do
    guard (headerOK header)
    let .ok ts := RestArguments.lex body | none
    let p ← RestArguments.parse ts
    guard (RestArguments.approved p)
    return kind
  | ["restCapture"] => do
    guard (headerOK header)
    let .ok ts := RestCapture.lex body | none
    let p ← RestCapture.parse ts
    guard (RestCapture.approved p)
    return kind
  | ["restSubclass"] => do
    guard (headerOK header)
    let .ok ts := RestSubclass.lex body | none
    let p ← RestSubclass.parse ts
    guard (RestSubclass.approved p)
    return kind
  | ["formalPatterns"] => do
    guard (headerOK header)
    let .ok ts := FormalPatterns.lex body | none
    let p ← FormalPatterns.parse ts
    guard (FormalPatterns.approved p)
    return kind
  | ["awaitName"] => do
    guard (headerOK header)
    let .ok ts := AwaitName.lex body | none
    let p ← AwaitName.parse ts
    guard (AwaitName.approved p)
    return kind
  | ["asyncAwaitReaction"] => do
    guard (headerOK header)
    let .ok ts := AwaitReaction.lex body | none
    let p ← AwaitReaction.parse ts
    guard (AwaitReaction.approved p)
    return kind
  | ["asyncAwaitOrder"] => do
    guard (headerOK header)
    let .ok ts := AwaitOrder.lex body | none
    let p ← AwaitOrder.parse ts
    guard (AwaitOrder.approved p)
    return kind
  | ["derivedThis"] => do
    guard (headerOK header)
    let .ok ts := DerivedThis.lex body | none
    let p ← DerivedThis.parse ts
    guard (DerivedThis.approved p)
    return kind
  | ["derivedReturn"] => do
    guard (headerOK header)
    let .ok ts := DerivedReturn.lex body | none
    let p ← DerivedReturn.parse ts
    guard (DerivedReturn.approved p)
    return kind
  | ["asyncClassSuper"] => do
    guard (headerOK header)
    let .ok ts := AsyncClassSuper.lex body | none
    let p ← AsyncClassSuper.parse ts
    guard (AsyncClassSuper.approved true p)
    return kind
  | ["classPromise"] => do
    guard (headerOK header)
    let .ok ts := AsyncClassSuper.lex body | none
    let p ← AsyncClassSuper.parse ts
    guard (AsyncClassSuper.approved false p)
    return kind
  | ["classInnerName"] => do
    guard (headerOK header)
    let .ok ts := ClassInnerName.lex body | none
    let p ← ClassInnerName.parse ts
    guard (ClassInnerName.approved p)
    return kind
  | ["classEntry"] => do
    guard (headerOK header)
    let .ok ts := ClassEntry.lex body | none
    let p ← ClassEntry.parse ts
    guard (ClassEntry.approved p)
    return kind
  | ["callerPolicyStrict"] => do
    guard (headerOK header)
    let .ok ts := CallerPolicy.lex body | none
    let p ← CallerPolicy.parse ts
    guard (CallerPolicy.approved .strict p)
    return kind
  | ["callerPolicy"] => do
    guard (headerOK header)
    let .ok ts := CallerPolicy.lex body | none
    let p ← CallerPolicy.parse ts
    guard (CallerPolicy.approved .direct p)
    return kind
  | ["callerPolicyDynamic"] => do
    guard (headerOK header)
    let .ok ts := CallerPolicy.lex body | none
    let p ← CallerPolicy.parse ts
    guard (CallerPolicy.approved .generated p)
    return kind
  | ["callerLegacy"] => do
    guard (headerOK header)
    let .ok ts := CallerPolicy.lex body | none
    let p ← CallerPolicy.parse ts
    guard (CallerPolicy.approved .legacy p)
    return kind
  | ["callerLegacyDynamic"] => do
    guard (headerOK header)
    let .ok ts := CallerPolicy.lex body | none
    let p ← CallerPolicy.parse ts
    guard (CallerPolicy.approved .legacyGenerated p)
    return kind
  | ["classPoison"] => do
    guard (headerOK header)
    let .ok ts := ClassPoison.lex body | none
    let p ← ClassPoison.parse ts
    guard (ClassPoison.approved p)
    return kind
  | ["classLabels"] => do
    guard (headerOK header)
    let .ok ts := ClassLabels.lex body | none
    let p ← ClassLabels.parse ts
    guard (ClassLabels.approved p)
    return kind
  | ["classCaptureArgs"] => do
    guard (headerOK header)
    let .ok ts := ClassCaptureArgs.lex body | none
    let p ← ClassCaptureArgs.parse ts
    guard (ClassCaptureArgs.approved p)
    return kind
  | ["classForwardArgs"] => do
    guard (headerOK header)
    let .ok ts := ClassForwardArgs.lex body | none
    let p ← ClassForwardArgs.parse ts
    guard (ClassForwardArgs.approved p)
    return kind
  | ["simpleFormal"] => do
    guard (headerOK header)
    let .ok ts := SimpleFormal.lex body | none
    let p ← SimpleFormal.parse ts
    guard (SimpleFormal.approved p)
    return kind
  | ["simpleFormalEval"] => do
    guard (headerOK header)
    let .ok ts := SimpleFormalEval.lex body | none
    let p ← SimpleFormalEval.parse ts
    guard (SimpleFormalEval.approved p)
    return kind
  | ["immediateCalls"] => do
    guard (headerOK header)
    let .ok ts := ImmediateCalls.lex body | none
    let p ← ImmediateCalls.parse ts
    guard (ImmediateCalls.approved p)
    return kind
  | ["scriptReceiver"] => do
    guard (headerOK header)
    let .ok ts := ScriptReceiver.lex body | none
    let p ← ScriptReceiver.parse ts
    guard (ScriptReceiver.approved .plain p)
    return kind
  | ["scriptReceiverSloppy"] => do
    guard (headerOK header)
    let .ok ts := ScriptReceiver.lex body | none
    let p ← ScriptReceiver.parse ts
    guard (ScriptReceiver.approved .sloppy p)
    return kind
  | ["scriptReceiverDynamic"] => do
    guard (headerOK header)
    let .ok ts := ScriptReceiver.lex body | none
    let p ← ScriptReceiver.parse ts
    guard (ScriptReceiver.approved .dynamic p)
    return kind
  | ["annexEscape"] => do
    guard (headerOK header)
    let .ok ts := AnnexEscape.lex body | none
    let p ← AnnexEscape.parse ts
    guard (AnnexEscape.approved p)
    return kind
  | ["annexEscapeScalar"] => do
    guard (headerOK header)
    let .ok ts := AnnexEscapeScalar.lex body | none
    let p ← AnnexEscapeScalar.parse ts
    guard (AnnexEscapeScalar.approved p)
    return kind
  | ["annexEscapeSurface"] => do
    guard (headerOK header)
    let .ok ts := AnnexEscapeSurface.lex body | none
    let p ← AnnexEscapeSurface.parse ts
    guard (AnnexEscapeSurface.approved false p)
    return kind
  | ["annexEscapeSurfaceProperty"] => do
    guard (headerOK header)
    let .ok ts := AnnexEscapeSurface.lex body | none
    let p ← AnnexEscapeSurface.parse ts
    guard (AnnexEscapeSurface.approved true p)
    return kind
  | ["annexEscapeHooks"] => do
    guard (headerOK header)
    let .ok ts := AnnexEscapeHooks.lex body | none
    let p ← AnnexEscapeHooks.parse ts
    guard (AnnexEscapeHooks.approved p)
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
