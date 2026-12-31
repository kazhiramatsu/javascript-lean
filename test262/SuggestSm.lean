import Test262StringReplaceMatrix
import Test262SmCompile
import Test262SmEvalSyntax
import Test262SmGenerated
import Test262SmAwaitParams
import Test262SmAwaitArrow
import Test262SmAsyncConstruct
import Test262SmAsyncProperty
import Test262SmAsyncEscape
import Test262SmAsyncString
import Test262SmDelegate
import Test262SmShell
import Test262SmPoison
import Test262SmDispatch
import Test262SmNonObject
import Test262SmBreak
import Test262SmClose
import Test262SmPromiseMeta
import Test262SmPromiseReaction
import Test262SmGeneratorJob
import Test262SmFinally
import Test262SmGeneratorObjects
import Test262SmYieldIdentifier
import Test262SmCapturedGc
import Test262SmGeneratorRows
import Test262SmGeneratorSyntax
import Test262SmGeneratorRuntime
import Test262SmIterationGc
import Test262SmStrictSyntax
import Test262SmStrictControl
import Test262SmStrictFormals
import Test262SmStrictLegacy
import Test262SmStrictPrologue
import Test262SmStrictStatement
import Test262SmStrictProperties
import Test262SmStrictArray
import Test262SmStrictShrink
import Test262SmStrictWrites
import Test262SmStrictLast
import Test262SmStrictFrozen
import Test262SmStrictReceiver
import Test262SmStrictSlots
import Test262SmStrictPut
import Test262SmStrictGet
import Test262SmStrictMethod
import Test262SmStrictBindings
import Test262SmStrictLength
import Test262SmStrictRebind
import Test262SmStrictEval
import Test262SmStrictOrigin
import Test262SmStrictGlobal
import Test262SmClassLoop
import Test262SmClassCatch
import Test262SmClassEval
import Test262SmClassArrow
import Test262SmClassStash
import Test262SmSuperDispatch
import Test262SmSuperOrder
import Test262SmSuperProxy
import Test262SmSuperSyntax
import Test262SmSuperOnce
import Test262SmSuperSpread
import Test262SmClassReject
import Test262SmSuperRoute
import Test262SmFieldBinding
import Test262SmClassEnvironments
import Test262SmTargetCall
import Test262SmTargetLexical
import Test262SmTargetArgs
import Test262SmTargetMethods
import Test262SmTargetDefaults
import Test262SmTargetRealm
import Test262SmArrayTarget
import Test262SmArraySubclass
import Test262SmClassDirect
import Test262SmSuperAccess
import Test262SmSuperDelete
import Test262SmSuperAbsent
import Test262SmSuperRefusal
import Test262SmSuperIteration
import Test262SmSuperUpdate
import Test262SmSuperPattern
import Test262SmSuperHome
import Test262SmSuperPrimitive
import Test262SmSuperSelect
import Test262SmSuperSequence
import Test262SmSuperBypass
import Test262SmSuperEval
import Test262SmSuperDepth
import Test262SmSuperProxyChain
import Test262SmClassMembers
import Test262SmClassConstruct
import Test262SmClassOverwrite
import Test262SmClassLabels
import Test262FunctionClassThrow
import Test262FunctionProxyThrow
import Test262SmClassPrototype
import Test262SmClassInstalled
import Test262FunctionEarlyEval
import Test262SmClassProperty
import Test262SmClassStrict
import Test262SmClassAccessorSyntax
import Test262SmClassText
import Test262SmMethodYield
import Test262SmMethodLiteral
import Test262SmClassHeritage
import Test262SmClassBound
import Test262SmClassBuiltins
import Test262SmTypedDetach
import Test262SmTypedSearch
import Test262SmTypedBuffer
import Test262SmTypedCoerce
import Test262SmTypedFill
import Test262SmTypedReplace
import Test262SmTypedSet
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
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
  | ["smAsyncString"] => do
    guard (headerOK header)
    let .ok ts := SmAsyncString.lex body | none
    let p ← SmAsyncString.parse ts
    guard (SmAsyncString.approved p)
    return kind
  | ["smDelegate"] => do
    guard (headerOK header)
    let .ok ts := SmDelegate.lex body | none
    let p ← SmDelegate.parse ts
    guard (SmDelegate.approved p)
    return kind
  | ["smShell"] => do
    guard (headerOK header)
    let .ok ts := SmShell.lex body | none
    let p ← SmShell.parse ts
    guard (SmShell.approved p)
    return kind
  | ["smPoison"] => do
    guard (headerOK header)
    let .ok ts := SmPoison.lex body | none
    let p ← SmPoison.parse ts
    guard (SmPoison.approved p)
    return kind
  | ["smDispatch"] => do
    guard (headerOK header)
    let .ok ts := SmDispatch.lex body | none
    let p ← SmDispatch.parse ts
    guard (SmDispatch.approved p)
    return kind
  | ["smNonObject"] => do
    guard (headerOK header)
    let .ok ts := SmNonObject.lex body | none
    let p ← SmNonObject.parse ts
    guard (SmNonObject.approved p)
    return kind
  | ["smBreak"] => do
    guard (headerOK header)
    let .ok ts := SmBreak.lex body | none
    let p ← SmBreak.parse ts
    guard (SmBreak.approved p)
    return kind
  | ["smClose"] => do
    guard (headerOK header)
    let .ok ts := SmClose.lex body | none
    let p ← SmClose.parse ts
    guard (SmClose.approved p)
    return kind
  | ["smPromiseMeta"] => do
    guard (headerOK header)
    let .ok ts := SmPromiseMeta.lex body | none
    let p ← SmPromiseMeta.parse ts
    guard (SmPromiseMeta.approved p)
    return kind
  | ["smPromiseReaction"] => do
    guard (headerOK header)
    let .ok ts := SmPromiseReaction.lex body | none
    let p ← SmPromiseReaction.parse ts
    guard (SmPromiseReaction.approved false p)
    return kind
  | ["smPromiseGetV"] => do
    guard (headerOK header)
    let .ok ts := SmPromiseReaction.lex body | none
    let p ← SmPromiseReaction.parse ts
    guard (SmPromiseReaction.onlyStrict p && SmPromiseReaction.approved true p)
    return kind
  | ["smGeneratorJob"] => do
    guard (headerOK header)
    let .ok ts := SmGeneratorJob.lex body | none
    let p ← SmGeneratorJob.parse ts
    guard (SmGeneratorJob.approved p)
    return kind
  | ["smFinally"] => do
    guard (headerOK header)
    let .ok ts := SmFinally.lex body | none
    let p ← SmFinally.parse ts
    guard (SmFinally.approved p)
    return kind
  | ["smGeneratorObjects"] => do
    guard (headerOK header)
    let .ok ts := SmGeneratorObjects.lex body | none
    let p ← SmGeneratorObjects.parse ts
    guard (SmGeneratorObjects.approved p)
    return kind
  | ["smYieldIdentifier"] => do
    guard (headerOK header)
    let .ok ts := SmYieldIdentifier.lex body | none
    let p ← SmYieldIdentifier.parse ts
    guard (SmYieldIdentifier.approved p)
    return kind
  | ["smCapturedGc"] => do
    guard (headerOK header)
    let .ok ts := SmCapturedGc.lex body | none
    let p ← SmCapturedGc.parse ts
    guard (SmCapturedGc.approved p)
    return kind
  | ["smGeneratorRows"] => do
    guard (headerOK header)
    let .ok ts := SmGeneratorRows.lex body | none
    let p ← SmGeneratorRows.parse ts
    guard (SmGeneratorRows.approved p)
    return kind
  | ["smGeneratorSyntax"] => do
    guard (headerOK header)
    let .ok ts := SmGeneratorSyntax.lex body | none
    let p ← SmGeneratorSyntax.parse ts
    guard (SmGeneratorSyntax.approved p)
    return kind
  | ["smGeneratorRuntime"] => do
    guard (headerOK header)
    let .ok ts := SmGeneratorRuntime.lex body | none
    let p ← SmGeneratorRuntime.parse ts
    guard (SmGeneratorRuntime.approved p)
    return kind
  | ["smIterationGc"] => do
    guard (headerOK header)
    let .ok ts := SmIterationGc.lex body | none
    let p ← SmIterationGc.parse ts
    guard (SmIterationGc.approved p)
    return kind
  | ["smStrictSyntax"] => do
    guard (headerOK header)
    let .ok ts := SmStrictSyntax.lex body | none
    let p ← SmStrictSyntax.parse ts
    guard (SmStrictSyntax.approved p)
    return kind
  | ["smStrictControl"] => do
    guard (headerOK header)
    let .ok ts := SmStrictControl.lex body | none
    let p ← SmStrictControl.parse ts
    guard (SmStrictControl.approved p)
    return kind
  | ["smStrictFormals"] => do
    guard (headerOK header)
    let .ok ts := SmStrictFormals.lex body | none
    let p ← SmStrictFormals.parse ts
    guard (SmStrictFormals.approved p)
    return kind
  | ["smStrictLegacy"] => do
    guard (headerOK header)
    let .ok ts := SmStrictLegacy.lex body | none
    let p ← SmStrictLegacy.parse ts
    guard (SmStrictLegacy.approved p)
    return kind
  | ["smStrictPrologue"] => do
    guard (headerOK header)
    let .ok ts := SmStrictPrologue.lex body | none
    let p ← SmStrictPrologue.parse ts
    guard (SmStrictPrologue.approved false p)
    return kind
  | ["smStrictPrologueSloppy"] => do
    guard (headerOK header)
    let .ok ts := SmStrictPrologue.lex body | none
    let p ← SmStrictPrologue.parse ts
    guard (SmStrictPrologue.approved true p)
    return kind
  | ["smStrictStatement"] => do
    guard (headerOK header)
    let .ok ts := SmStrictStatement.lex body | none
    let p ← SmStrictStatement.parse ts
    guard (SmStrictStatement.approved p)
    return kind
  | ["smStrictProperties"] => do
    guard (headerOK header)
    let .ok ts := SmStrictProperties.lex body | none
    let p ← SmStrictProperties.parse ts
    guard (SmStrictProperties.approved p)
    return kind
  | ["smStrictArray"] => do
    guard (headerOK header)
    let .ok ts := SmStrictArray.lex body | none
    let p ← SmStrictArray.parse ts
    guard (SmStrictArray.approved p)
    return kind
  | ["smStrictShrink"] => do
    guard (headerOK header)
    let .ok ts := SmStrictShrink.lex body | none
    let p ← SmStrictShrink.parse ts
    guard (SmStrictShrink.approved p)
    return kind
  | ["smStrictWrites"] => do
    guard (headerOK header)
    let .ok ts := SmStrictWrites.lex body | none
    let p ← SmStrictWrites.parse ts
    guard (SmStrictWrites.approved p)
    return kind
  | ["smStrictLast"] => do
    guard (headerOK header)
    let .ok ts := SmStrictLast.lex body | none
    let p ← SmStrictLast.parse ts
    guard (SmStrictLast.approved p)
    return kind
  | ["smStrictFrozen"] => do
    guard (headerOK header)
    let .ok ts := SmStrictFrozen.lex body | none
    let p ← SmStrictFrozen.parse ts
    guard (SmStrictFrozen.approved p)
    return kind
  | ["smStrictReceiver"] => do
    guard (headerOK header)
    let .ok ts := SmStrictReceiver.lex body | none
    let p ← SmStrictReceiver.parse ts
    guard (SmStrictReceiver.approved false p && SmStrictReceiver.approved true p)
    return kind
  | ["smStrictReceiverSloppy"] => do
    guard (headerOK header)
    let .ok ts := SmStrictReceiver.lex body | none
    let p ← SmStrictReceiver.parse ts
    guard (SmStrictReceiver.approved false p)
    return kind
  | ["smStrictSlots"] => do
    guard (headerOK header)
    let .ok ts := SmStrictSlots.lex body | none
    let p ← SmStrictSlots.parse ts
    guard (SmStrictSlots.approved p)
    return kind
  | ["smStrictPut"] => do
    guard (headerOK header)
    let .ok ts := SmStrictPut.lex body | none
    let p ← SmStrictPut.parse ts
    guard (SmStrictPut.approved false p && SmStrictPut.approved true p)
    return kind
  | ["smStrictPutSloppy"] => do
    guard (headerOK header)
    let .ok ts := SmStrictPut.lex body | none
    let p ← SmStrictPut.parse ts
    guard (SmStrictPut.approved false p)
    return kind
  | ["smStrictGet"] => do
    guard (headerOK header)
    let .ok ts := SmStrictGet.lex body | none
    let p ← SmStrictGet.parse ts
    guard (SmStrictGet.approved p)
    return kind
  | ["smStrictMethod"] => do
    guard (headerOK header)
    let .ok ts := SmStrictMethod.lex body | none
    let p ← SmStrictMethod.parse ts
    guard (SmStrictMethod.approved false p && SmStrictMethod.approved true p)
    return kind
  | ["smStrictBindings"] => do
    guard (headerOK header)
    let .ok ts := SmStrictBindings.lex body | none
    let p ← SmStrictBindings.parse ts
    guard (SmStrictBindings.approved false p && SmStrictBindings.approved true p)
    return kind
  | ["smStrictBindingsSloppy"] => do
    guard (headerOK header)
    let .ok ts := SmStrictBindings.lex body | none
    let p ← SmStrictBindings.parse ts
    guard (SmStrictBindings.approved false p)
    return kind
  | ["smStrictLength"] => do
    guard (headerOK header)
    let .ok ts := SmStrictLength.lex body | none
    let p ← SmStrictLength.parse ts
    guard (SmStrictLength.approved false p && SmStrictLength.approved true p)
    return kind
  | ["smStrictRebind"] => do
    guard (headerOK header)
    let .ok ts := SmStrictRebind.lex body | none
    let p ← SmStrictRebind.parse ts
    guard (SmStrictRebind.approved p)
    return kind
  | ["smStrictEval"] => do
    guard (headerOK header)
    let .ok ts := SmStrictEval.lex body | none
    let p ← SmStrictEval.parse ts
    guard (SmStrictEval.approved p)
    return kind
  | ["smStrictOrigin"] => do
    guard (headerOK header)
    let .ok ts := SmStrictOrigin.lex body | none
    let p ← SmStrictOrigin.parse ts
    guard (SmStrictOrigin.approved false p && SmStrictOrigin.approved true p)
    return kind
  | ["stringReplaceMatrix"] => do
    guard (headerOK header)
    let lines ← StringReplaceMatrix.chunks body
    guard (StringReplaceMatrix.check (lines.toList.map Prod.snd))
    return kind
  | ["smStrictGlobal"] => do
    guard (headerOK header)
    let .ok ts := SmStrictGlobal.lex body | none
    let p ← SmStrictGlobal.parse ts
    guard (SmStrictGlobal.approved p)
    return kind
  | ["smClassLoop"] => do
    guard (headerOK header)
    let .ok ts := SmClassLoop.lex body | none
    let p ← SmClassLoop.parse ts
    guard (SmClassLoop.approved p)
    return kind
  | ["smClassCatch"] => do
    guard (headerOK header)
    let .ok ts := SmClassCatch.lex body | none
    let p ← SmClassCatch.parse ts
    guard (SmClassCatch.approved p)
    return kind
  | ["smClassEval"] => do
    guard (headerOK header)
    let .ok ts := SmClassEval.lex body | none
    let p ← SmClassEval.parse ts
    guard (SmClassEval.approved p)
    return kind
  | ["smClassArrow"] => do
    guard (headerOK header)
    let .ok ts := SmClassArrow.lex body | none
    let p ← SmClassArrow.parse ts
    guard (SmClassArrow.approved p)
    return kind
  | ["smClassStash"] => do
    guard (headerOK header)
    let .ok ts := SmClassStash.lex body | none
    let p ← SmClassStash.parse ts
    guard (SmClassStash.approved p)
    return kind
  | ["smSuperDispatch"] => do
    guard (headerOK header)
    let .ok ts := SmSuperDispatch.lex body | none
    let p ← SmSuperDispatch.parse ts
    guard (SmSuperDispatch.approved p)
    return kind
  | ["smSuperOrder"] => do
    guard (headerOK header)
    let .ok ts := SmSuperOrder.lex body | none
    let p ← SmSuperOrder.parse ts
    guard (SmSuperOrder.approved p)
    return kind
  | ["smSuperProxy"] => do
    guard (headerOK header)
    let .ok ts := SmSuperProxy.lex body | none
    let p ← SmSuperProxy.parse ts
    guard (SmSuperProxy.approved p)
    return kind
  | ["smSuperSyntax"] => do
    guard (headerOK header)
    let .ok ts := SmSuperSyntax.lex body | none
    let p ← SmSuperSyntax.parse ts
    guard (SmSuperSyntax.approved false p && SmSuperSyntax.approved true p)
    return kind
  | ["smSuperOnce"] => do
    guard (headerOK header)
    let .ok ts := SmSuperOnce.lex body | none
    let p ← SmSuperOnce.parse ts
    guard (SmSuperOnce.approved p)
    return kind
  | ["smSuperSpread"] => do
    guard (headerOK header)
    let .ok ts := SmSuperSpread.lex body | none
    let p ← SmSuperSpread.parse ts
    guard (SmSuperSpread.approved p)
    return kind
  | ["smClassReject"] => do
    guard (headerOK header)
    let .ok ts := SmClassReject.lex body | none
    let p ← SmClassReject.parse ts
    guard (SmClassReject.approved p)
    return kind
  | ["smSuperRoute"] => do
    guard (headerOK header)
    let .ok ts := SmSuperRoute.lex body | none
    let p ← SmSuperRoute.parse ts
    guard (SmSuperRoute.approved p)
    return kind
  | ["smFieldBinding"] => do
    guard (headerOK header)
    let .ok ts := SmFieldBinding.lex body | none
    let p ← SmFieldBinding.parse ts
    guard (SmFieldBinding.approved false p)
    return kind
  | ["smFieldBindingEval"] => do
    guard (headerOK header)
    let .ok ts := SmFieldBinding.lex body | none
    let p ← SmFieldBinding.parse ts
    guard (SmFieldBinding.approved true p)
    return kind
  | ["smClassEnvironments"] => do
    guard (headerOK header)
    let .ok ts := SmClassEnvironments.lex body | none
    let p ← SmClassEnvironments.parse ts
    guard (SmClassEnvironments.approved p)
    return kind
  | ["smTargetCall"] => do
    guard (headerOK header)
    let .ok ts := SmTargetCall.lex body | none
    let p ← SmTargetCall.parse ts
    guard (SmTargetCall.approved false p)
    return kind
  | ["smTargetCallDynamic"] => do
    guard (headerOK header)
    let .ok ts := SmTargetCall.lex body | none
    let p ← SmTargetCall.parse ts
    guard (SmTargetCall.approved true p)
    return kind
  | ["smTargetLexical"] => do
    guard (headerOK header)
    let .ok ts := SmTargetLexical.lex body | none
    let p ← SmTargetLexical.parse ts
    guard (SmTargetLexical.approved p)
    return kind
  | ["smTargetArgs"] => do
    guard (headerOK header)
    let .ok ts := SmTargetArgs.lex body | none
    let p ← SmTargetArgs.parse ts
    guard (SmTargetArgs.approved p)
    return kind
  | ["smTargetMethods"] => do
    guard (headerOK header)
    let .ok ts := SmTargetMethods.lex body | none
    let p ← SmTargetMethods.parse ts
    guard (SmTargetMethods.approved p)
    return kind
  | ["smTargetDefaults"] => do
    guard (headerOK header)
    let .ok ts := SmTargetDefaults.lex body | none
    let p ← SmTargetDefaults.parse ts
    guard (SmTargetDefaults.approved p)
    return kind
  | ["smTargetRealm"] => do
    guard (headerOK header)
    let .ok ts := SmTargetRealm.lex body | none
    let p ← SmTargetRealm.parse ts
    guard (SmTargetRealm.approved p)
    return kind
  | ["smArrayTarget"] => do
    guard (headerOK header)
    let .ok ts := SmArrayTarget.lex body | none
    let p ← SmArrayTarget.parse ts
    guard (SmArrayTarget.approved p)
    return kind
  | ["smArraySubclass"] => do
    guard (headerOK header)
    let .ok ts := SmArraySubclass.lex body | none
    let p ← SmArraySubclass.parse ts
    guard (SmArraySubclass.approved p)
    return kind
  | ["smClassDirect"] => do
    guard (headerOK header)
    let .ok ts := SmClassDirect.lex body | none
    let p ← SmClassDirect.parse ts
    guard (SmClassDirect.approved p)
    return kind
  | ["smSuperAccess"] => do
    guard (headerOK header)
    let .ok ts := SmSuperAccess.lex body | none
    let p ← SmSuperAccess.parse ts
    guard (SmSuperAccess.approved false p && SmSuperAccess.approved true p)
    return kind
  | ["smSuperDelete"] => do
    guard (headerOK header)
    let .ok ts := SmSuperDelete.lex body | none
    let p ← SmSuperDelete.parse ts
    guard (SmSuperDelete.approved false p && SmSuperDelete.approved true p)
    return kind
  | ["smSuperAbsent"] => do
    guard (headerOK header)
    let .ok ts := SmSuperAbsent.lex body | none
    let p ← SmSuperAbsent.parse ts
    guard (SmSuperAbsent.approved false p && SmSuperAbsent.approved true p)
    return kind
  | ["smSuperRefusal"] => do
    guard (headerOK header)
    let .ok ts := SmSuperRefusal.lex body | none
    let p ← SmSuperRefusal.parse ts
    guard (SmSuperRefusal.approved false p && SmSuperRefusal.approved true p)
    return kind
  | ["smSuperRefusalSloppy"] => do
    guard (headerOK header)
    let .ok ts := SmSuperRefusal.lex body | none
    let p ← SmSuperRefusal.parse ts
    guard (SmSuperRefusal.approved false p)
    return kind
  | ["smSuperIteration"] => do
    guard (headerOK header)
    let .ok ts := SmSuperIteration.lex body | none
    let p ← SmSuperIteration.parse ts
    guard (SmSuperIteration.approved p)
    return kind
  | ["smSuperUpdate"] => do
    guard (headerOK header)
    let .ok ts := SmSuperUpdate.lex body | none
    let p ← SmSuperUpdate.parse ts
    guard (SmSuperUpdate.approved false p && SmSuperUpdate.approved true p)
    return kind
  | ["smSuperPattern"] => do
    guard (headerOK header)
    let .ok ts := SmSuperPattern.lex body | none
    let p ← SmSuperPattern.parse ts
    guard (SmSuperPattern.approved p)
    return kind
  | ["smSuperHome"] => do
    guard (headerOK header)
    let .ok ts := SmSuperHome.lex body | none
    let p ← SmSuperHome.parse ts
    guard (SmSuperHome.approved p)
    return kind
  | ["smSuperPrimitive"] => do
    guard (headerOK header)
    let .ok ts := SmSuperPrimitive.lex body | none
    let p ← SmSuperPrimitive.parse ts
    guard (SmSuperPrimitive.approved p)
    return kind
  | ["smSuperSelect"] => do
    guard (headerOK header)
    let .ok ts := SmSuperSelect.lex body | none
    let p ← SmSuperSelect.parse ts
    guard (SmSuperSelect.approved p)
    return kind
  | ["smSuperSequence"] => do
    guard (headerOK header)
    let .ok ts := SmSuperSequence.lex body | none
    let p ← SmSuperSequence.parse ts
    guard (SmSuperSequence.approved p)
    return kind
  | ["smSuperBypass"] => do
    guard (headerOK header)
    let .ok ts := SmSuperBypass.lex body | none
    let p ← SmSuperBypass.parse ts
    guard (SmSuperBypass.approved p)
    return kind
  | ["smSuperEval"] => do
    guard (headerOK header)
    let .ok ts := SmSuperEval.lex body | none
    let p ← SmSuperEval.parse ts
    guard (SmSuperEval.approved p)
    return kind
  | ["smSuperDepth"] => do
    guard (headerOK header)
    let .ok ts := SmSuperDepth.lex body | none
    let p ← SmSuperDepth.parse ts
    guard (SmSuperDepth.approved p)
    return kind
  | ["functionClassThrow"] | ["functionClassThrowRealm"] => do
    guard (headerOK header)
    let .ok ts := FunctionClassThrow.lexAll body | none
    let p ← FunctionClassThrow.parse ts
    guard (FunctionClassThrow.check p)
    let remote := match p.route with | .declaration => false | .eval .. => true
    guard (remote == (kind == "functionClassThrowRealm"))
    return kind
  | ["functionProxyThrow"] | ["functionProxyThrowRealm"] => do
    guard (headerOK header)
    let .ok ts := FunctionProxyThrow.lexAll body | none
    let p ← FunctionProxyThrow.parse ts
    guard (FunctionProxyThrow.check p)
    let remote := match p.site with | .caller => false | .other => true
    guard (remote == (kind == "functionProxyThrowRealm"))
    return kind
  | ["functionEarlyEval"] | ["functionEarlyEvalSloppy"] => do
    guard (headerOK header)
    let .ok ts := FunctionEarlyEval.lex body | none
    let p ← FunctionEarlyEval.parse ts
    guard (FunctionEarlyEval.check false p)
    guard (FunctionEarlyEval.check true p == (kind == "functionEarlyEval"))
    return kind
  | ["smSuperProxyChain"] => do
    guard (headerOK header)
    let .ok ts := SmSuperProxyChain.lex body | none
    let p ← SmSuperProxyChain.parse ts
    guard (SmSuperProxyChain.approved p)
    return kind
  | ["smClassMembers"] => do
    guard (headerOK header)
    let .ok ts := SmClassMembers.lex body | none
    let p ← SmClassMembers.parse ts
    guard (SmClassMembers.approved p)
    return kind
  | ["smClassConstruct"] => do
    guard (headerOK header)
    let .ok ts := SmClassConstruct.lex body | none
    let p ← SmClassConstruct.parse ts
    guard (SmClassConstruct.approved p)
    return kind
  | ["smClassOverwrite"] => do
    guard (headerOK header)
    let .ok ts := SmClassOverwrite.lex body | none
    let p ← SmClassOverwrite.parse ts
    guard (SmClassOverwrite.approved p)
    return kind
  | ["smClassLabels"] => do
    guard (headerOK header)
    let .ok ts := SmClassLabels.lex body | none
    let p ← SmClassLabels.parse ts
    guard (SmClassLabels.approved p)
    return kind
  | ["smClassPrototype"] => do
    guard (headerOK header)
    let .ok ts := SmClassPrototype.lex body | none
    let p ← SmClassPrototype.parse ts
    guard (SmClassPrototype.approved p)
    return kind
  | ["smClassInstalled"] => do
    guard (headerOK header)
    let .ok ts := SmClassInstalled.lex body | none
    let p ← SmClassInstalled.parse ts
    guard (SmClassInstalled.approved p)
    return kind
  | ["smClassProperty"] => do
    guard (headerOK header)
    let .ok ts := SmClassProperty.lex body | none
    let p ← SmClassProperty.parse ts
    guard (SmClassProperty.approved p)
    return kind
  | ["smClassStrict"] => do
    guard (headerOK header)
    let .ok ts := SmClassStrict.lex body | none
    let p ← SmClassStrict.parse ts
    guard (SmClassStrict.approved p)
    return kind
  | ["smClassAccessorSyntax"] => do
    guard (headerOK header)
    let .ok ts := SmClassAccessorSyntax.lex body | none
    let p ← SmClassAccessorSyntax.parse ts
    guard (SmClassAccessorSyntax.approved p)
    return kind
  | ["smClassText"] => do
    guard (headerOK header)
    let .ok ts := SmClassText.lex body | none
    let p ← SmClassText.parse ts
    guard (SmClassText.approved p)
    return kind
  | ["smMethodYield"] => do
    guard (headerOK header)
    let .ok ts := SmMethodYield.lex body | none
    let p ← SmMethodYield.parse ts
    guard (SmMethodYield.approved p)
    return kind
  | ["smMethodLiteral"] => do
    guard (headerOK header)
    let .ok ts := SmMethodLiteral.lex body | none
    let p ← SmMethodLiteral.parse ts
    guard (SmMethodLiteral.approved p)
    return kind
  | ["smClassHeritage"] => do
    guard (headerOK header)
    let .ok ts := SmClassHeritage.lex body | none
    let p ← SmClassHeritage.parse ts
    guard (SmClassHeritage.approved p)
    return kind
  | ["smClassBound"] => do
    guard (headerOK header)
    let .ok ts := SmClassBound.lex body | none
    let p ← SmClassBound.parse ts
    guard (SmClassBound.approved p)
    return kind
  | ["smClassBuiltins"] => do
    guard (headerOK header)
    let .ok ts := SmClassBuiltins.lex body | none
    let p ← SmClassBuiltins.parse ts
    guard (SmClassBuiltins.approved p)
    return kind
  | ["smTypedDetach"] => do
    guard (headerOK header)
    let .ok ts := SmTypedDetach.lex body | none
    let p ← SmTypedDetach.parse ts
    guard (SmTypedDetach.approved p)
    return kind
  | ["smTypedSearch"] => do
    guard (headerOK header)
    let .ok ts := SmTypedSearch.lex body | none
    let p ← SmTypedSearch.parse ts
    guard (SmTypedSearch.approved p)
    return kind
  | ["smTypedBuffer"] => do
    guard (headerOK header)
    let .ok ts := SmTypedBuffer.lex body | none
    let p ← SmTypedBuffer.parse ts
    guard (SmTypedBuffer.approved p)
    return kind
  | ["smTypedCoerce"] => do
    guard (headerOK header)
    let .ok ts := SmTypedCoerce.lex body | none
    let p ← SmTypedCoerce.parse ts
    guard (SmTypedCoerce.approved p)
    return kind
  | ["smTypedFill"] => do
    guard (headerOK header)
    let .ok ts := SmTypedFill.lex body | none
    let p ← SmTypedFill.parse ts
    guard (SmTypedFill.approved p)
    return kind
  | ["smTypedReplace"] => do
    guard (headerOK header)
    let .ok ts := SmTypedReplace.lex body | none
    let p ← SmTypedReplace.parse ts
    guard (SmTypedReplace.approved p)
    return kind
  | ["smTypedSet"] => do
    guard (headerOK header)
    let .ok ts := SmTypedSet.lex body | none
    let p ← SmTypedSet.parse ts
    guard (p.needsDetach == false)
    guard (SmTypedSet.approved p)
    return kind
  | ["smTypedSetDetach"] => do
    guard (headerOK header)
    let .ok ts := SmTypedSet.lex body | none
    let p ← SmTypedSet.parse ts
    guard (p.needsDetach == true)
    guard (SmTypedSet.approved p)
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
