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
import Test262StringReplaceThis
import Test262StringReplaceCoerce
import Test262StringMatchGroups
import Test262StringSplitFault
import Test262StringSplitTagged
import Test262StringSplitConstruct
import Test262StringNestedSpan
import Test262StringSpanCalls
import Test262StringMethodArity
import Test262StringMethodProbe
import Test262StringArrayIndex
import Test262StringIndexHooks
import Test262StringContextReplace
import Test262StringAtPrimitive
import Test262StringSplitPower
import Test262StringNumberSplitPower
import Test262StringFunctionSpan
import Test262StringBoundMatch
import Test262StringBoundSplit
import Test262RegExpCharacterClasses
import Test262RegExpDirectional
import Test262RegExpDirectionalVar
import Test262RegExpMeasured
import Test262RegExpReferences
import Test262RegExpPairKeys
import Test262RegExpResultProbe
import Test262RegExpOwnGroups
import Test262RegExpGroupOrder
import Test262RegExpMatchSlots
import Test262RegExpMatchDepth
import Test262RegExpNamedSeparator
import Test262RegExpNamedIterator
import Test262SpeciesMeta
import Test262SpeciesIdentity
import Test262RegExpReceiver
import Test262StringGetMethod
import Test262RegExpUnicodeRows
import Test262RegExpCaptureReset
import Test262RegExpFoldClassCertified
import Test262RegExpFoldEdge
import Test262RegExpFoldMatrix
import Test262RegExpFoldIntervals
import Test262RegExpCaseProbe
import Test262RegExpCaseTable
import Test262RegExpStrictReset
import Test262RegExpGlobalUpdate
import Test262RegExpReplaceCounter
import Test262RegExpCallableResult
import Test262RegExpExecFallback
import Test262RegExpExecIdentity
import Test262RegExpFrozen
import Test262RegExpIndexCounter
import Test262RegExpCompileCommit
import Test262RegExpLiveCursor
import Test262RegExpFlagHook
import Test262RegExpStickyChain
import Test262RegExpExecMatrix
import Test262RegExpReplaceCompile
import Test262RegExpReplaceGetter
import Test262RegExpFlagSwap
import Test262RegExpSplitSwap
import Test262RegExpSplitDeleted
import Test262RegExpSplitIsRegExp
import Test262RegExpSplitBorrowed
import Test262RegExpSplitOvershoot
import Test262RegExpSplitInherited
import Test262RegExpTestCursor
import Test262RegExpTestTrailing
import Test262RegExpInventory
import Test262RegExpFlagViews
import Test262RegExpFlagEntries
import Test262RegExpFlagArgument
import Test262RegExpReparse
import Test262RegExpArity
import Test262RegExpVarTest
import Test262RegExpClassCapture
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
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
  | ["stringReplaceThis"] => do
    guard (headerOK header)
    let .ok ts := StringReplaceThis.lexAll body | none
    let p ← StringReplaceThis.parse ts
    guard (StringReplaceThis.check p)
    return kind
  | ["stringReplaceCoerce"] => do
    guard (headerOK header)
    let .ok ts := StringReplaceCoerce.lexAll body | none
    let p ← StringReplaceCoerce.parse ts
    guard (StringReplaceCoerce.check p)
    return kind
  | ["stringMatchGroups"] => do
    guard (headerOK header)
    let .ok ts := StringMatchGroups.lexAll body | none
    let p ← StringMatchGroups.parse ts
    guard (StringMatchGroups.check p)
    return kind
  | ["stringSplitFault"] => do
    guard (headerOK header)
    let .ok ts := StringSplitFault.lexAll body | none
    let p ← StringSplitFault.parse ts
    guard (StringSplitFault.check p)
    return kind
  | ["stringSplitTagged"] => do
    guard (headerOK header)
    let .ok ts := StringSplitTagged.lexAll body | none
    let p ← StringSplitTagged.parse ts
    guard (StringSplitTagged.check p)
    return kind
  | ["stringSplitConstruct"] => do
    guard (headerOK header)
    let .ok ts := StringSplitConstruct.lexAll body | none
    let p ← StringSplitConstruct.parse ts
    guard (StringSplitConstruct.check p)
    return kind
  | ["stringNestedSpan"] => do
    guard (headerOK header)
    let .ok ts := StringNestedSpan.lexAll body | none
    let p ← StringNestedSpan.parse ts
    guard (StringNestedSpan.check p)
    return kind
  | ["stringSpanCalls"] => do
    guard (headerOK header)
    let .ok ts := StringSpanCalls.lexAll body | none
    let p ← StringSpanCalls.parse ts
    guard (StringSpanCalls.check p)
    return kind
  | ["stringMethodArity"] => do
    guard (headerOK header)
    let .ok ts := StringMethodArity.lexAll body | none
    let p ← StringMethodArity.parse ts
    guard (StringMethodArity.check p)
    return kind
  | ["stringMethodProbe"] => do
    guard (headerOK header)
    let .ok ts := StringMethodProbe.lexAll body | none
    let p ← StringMethodProbe.parse ts
    guard (StringMethodProbe.check p)
    return kind
  | ["stringArrayIndex"] => do
    guard (headerOK header)
    let .ok ts := StringArrayIndex.lexAll body | none
    let p ← StringArrayIndex.parse ts
    guard (StringArrayIndex.check p)
    return kind
  | ["stringIndexHooks"] => do
    guard (headerOK header)
    let .ok ts := StringIndexHooks.lexAll body | none
    let p ← StringIndexHooks.parse ts
    guard (StringIndexHooks.check p)
    return kind
  | ["stringContextReplace"] => do
    guard (headerOK header)
    let .ok ts := StringContextReplace.lexAll body | none
    let p ← StringContextReplace.parse ts
    guard (StringContextReplace.check p)
    return kind
  | ["stringAtPrimitive"] => do
    guard (headerOK header)
    let .ok ts := StringAtPrimitive.lexAll body | none
    let p ← StringAtPrimitive.parse ts
    guard (StringAtPrimitive.check p)
    return kind
  | ["stringSplitPower"] => do
    guard (headerOK header)
    let .ok ts := StringSplitPower.lexAll body | none
    let p ← StringSplitPower.parse ts
    guard (StringSplitPower.check p)
    return kind
  | ["stringNumberSplitPower"] => do
    guard (headerOK header)
    let .ok ts := StringNumberSplitPower.lexAll body | none
    let p ← StringNumberSplitPower.parse ts
    guard (StringNumberSplitPower.check p)
    return kind
  | ["stringFunctionSpan"] => do
    guard (headerOK header)
    let .ok ts := StringFunctionSpan.lexAll body | none
    let p ← StringFunctionSpan.parse ts
    guard (StringFunctionSpan.check p)
    return kind
  | ["stringBoundMatch"] => do
    guard (headerOK header)
    let .ok ts := StringBoundMatch.lexAll body | none
    let p ← StringBoundMatch.parse ts
    guard (StringBoundMatch.check p)
    return kind
  | ["stringBoundSplit"] => do
    guard (headerOK header)
    let .ok ts := StringBoundSplit.lexAll body | none
    let p ← StringBoundSplit.parse ts
    guard (StringBoundSplit.check p)
    return kind
  | ["regExpCharacterClasses"] => do
    guard (headerOK header)
    let .ok ts := RegExpCharacterClasses.lexAll body | none
    let p ← RegExpCharacterClasses.parse ts
    guard (RegExpCharacterClasses.check p)
    return kind
  | ["regExpDirectional"] => do
    guard (headerOK header)
    let .ok ts := RegExpDirectional.lexAll body | none
    let p ← RegExpDirectional.parse ts
    guard (RegExpDirectional.check p)
    return kind
  | ["regExpDirectionalVar"] => do
    guard (headerOK header)
    let .ok ts := RegExpDirectionalVar.lexAll body | none
    let p ← RegExpDirectionalVar.parse ts
    guard (RegExpDirectionalVar.check p)
    return kind
  | ["regExpMeasured"] => do
    guard (headerOK header)
    let .ok ts := RegExpMeasured.lexAll body | none
    let p ← RegExpMeasured.parse ts
    guard (RegExpMeasured.check p)
    return kind
  | ["regExpReferences"] => do
    guard (headerOK header)
    let .ok ts := RegExpReferences.lexAll body | none
    let p ← RegExpReferences.parse ts
    guard (RegExpReferences.check p)
    return kind
  | ["regExpPairKeys"] => do
    guard (headerOK header)
    let .ok ts := RegExpPairKeys.lexAll body | none
    let p ← RegExpPairKeys.parse ts
    guard (RegExpPairKeys.check p)
    return kind
  | ["regExpResultProbe"] => do
    guard (headerOK header)
    let .ok ts := RegExpResultProbe.lexAll body | none
    let p ← RegExpResultProbe.parse ts
    guard (RegExpResultProbe.check p)
    return kind
  | ["regExpOwnGroups"] => do
    guard (headerOK header)
    let .ok ts := RegExpOwnGroups.lexAll body | none
    let p ← RegExpOwnGroups.parse ts
    guard (RegExpOwnGroups.check p)
    return kind
  | ["regExpGroupOrder"] => do
    guard (headerOK header)
    let .ok ts := RegExpGroupOrder.lexAll body | none
    let p ← RegExpGroupOrder.parse ts
    guard (RegExpGroupOrder.check p)
    return kind
  | ["regExpMatchSlots"] => do
    guard (headerOK header)
    let .ok ts := RegExpMatchSlots.lexAll body | none
    let p ← RegExpMatchSlots.parse ts
    guard (RegExpMatchSlots.check p)
    return kind
  | ["regExpMatchDepth"] => do
    guard (headerOK header)
    let .ok ts := RegExpMatchDepth.lexAll body | none
    let p ← RegExpMatchDepth.parse ts
    guard (RegExpMatchDepth.check p)
    return kind
  | ["regExpNamedSeparator"] => do
    guard (headerOK header)
    let .ok ts := RegExpNamedSeparator.lexAll body | none
    let p ← RegExpNamedSeparator.parse ts
    guard (RegExpNamedSeparator.check p)
    return kind
  | ["regExpNamedIterator"] => do
    guard (headerOK header)
    let .ok ts := RegExpNamedIterator.lexAll body | none
    let p ← RegExpNamedIterator.parse ts
    guard (RegExpNamedIterator.check p)
    return kind
  | ["speciesMeta"] => do
    guard (headerOK header)
    let .ok ts := SpeciesMeta.lexAll body | none
    let p ← SpeciesMeta.parse ts
    guard (SpeciesMeta.check p)
    return kind
  | ["speciesIdentity"] => do
    guard (headerOK header)
    let .ok ts := SpeciesIdentity.lexAll body | none
    let p ← SpeciesIdentity.parse ts
    guard (SpeciesIdentity.check p)
    return kind
  | ["regExpReceiver"] => do
    guard (headerOK header)
    let .ok ts := RegExpReceiver.lexAll body | none
    let p ← RegExpReceiver.parse ts
    guard (RegExpReceiver.check p)
    return kind
  | ["stringGetMethod"] => do
    guard (headerOK header)
    let .ok ts := StringGetMethod.lexAll body | none
    let p ← StringGetMethod.parse ts
    guard (StringGetMethod.check .same p)
    return kind
  | ["stringGetMethodCompare"] => do
    guard (headerOK header)
    let .ok ts := StringGetMethod.lexAll body | none
    let p ← StringGetMethod.parse ts
    guard (StringGetMethod.check .compareArray p)
    return kind
  | ["stringGetMethodDeep"] => do
    guard (headerOK header)
    let .ok ts := StringGetMethod.lexAll body | none
    let p ← StringGetMethod.parse ts
    guard (StringGetMethod.check .deepEqual p)
    return kind
  | ["regExpUnicodeRows"] => do
    guard (headerOK header)
    let .ok ts := RegExpUnicodeRows.lexAll body | none
    let p ← RegExpUnicodeRows.parse ts
    guard (RegExpUnicodeRows.check p)
    return kind
  | ["regExpCaptureReset"] => do
    guard (headerOK header)
    let .ok ts := RegExpCaptureReset.lexAll body | none
    let p ← RegExpCaptureReset.parse ts
    guard (RegExpCaptureReset.check p)
    return kind
  | ["regExpFoldClass"] => do
    guard (headerOK header)
    let .ok ts := RegExpFoldClass.lexAll body | none
    let p ← RegExpFoldClass.parse ts
    guard (RegExpFoldClass.check p)
    return kind
  | ["regExpFoldEdge"] => do
    guard (headerOK header)
    let .ok ts := RegExpFoldEdge.lexAll body | none
    let p ← RegExpFoldEdge.parse ts
    guard (RegExpFoldEdge.check p)
    return kind
  | ["regExpFoldMatrix"] => do
    guard (headerOK header)
    let ok ← RegExpFoldMatrix.candidate body
    guard ok
    return kind
  | ["regExpFoldIntervals"] => do
    guard (headerOK header)
    let .ok ts := RegExpFoldIntervals.lexAll body | none
    let p ← RegExpFoldIntervals.parse ts
    guard (RegExpFoldIntervals.check p)
    return kind
  | ["regExpCaseProbe"] => do
    guard (headerOK header)
    let .ok ts := RegExpCaseProbe.lexAll body | none
    let p ← RegExpCaseProbe.parse ts
    guard (RegExpCaseProbe.check p)
    return kind
  | ["regExpCaseTable"] => do
    guard (headerOK header)
    let .ok ts := RegExpCaseTable.lexAll body | none
    let p ← RegExpCaseTable.parse ts
    guard (RegExpCaseTable.check p)
    return kind
  | ["regExpStrictReset"] => do
    guard (headerOK header)
    let .ok ts := RegExpStrictReset.lexAll body | none
    let p ← RegExpStrictReset.parse ts
    guard (RegExpStrictReset.check p)
    return kind
  | ["regExpGlobalUpdate"] => do
    guard (headerOK header)
    let .ok ts := RegExpGlobalUpdate.lexAll body | none
    let p ← RegExpGlobalUpdate.parse ts
    guard (RegExpGlobalUpdate.check p)
    return kind
  | ["regExpReplaceCounter"] => do
    guard (headerOK header)
    let .ok ts := RegExpReplaceCounter.lexAll body | none
    let p ← RegExpReplaceCounter.parse ts
    guard (RegExpReplaceCounter.check p)
    return kind
  | ["regExpCallableResult"] => do
    guard (headerOK header)
    let .ok ts := RegExpCallableResult.lexAll body | none
    let p ← RegExpCallableResult.parse ts
    guard (RegExpCallableResult.check p)
    return kind
  | ["regExpExecFallback"] => do
    guard (headerOK header)
    let .ok ts := RegExpExecFallback.lexAll body | none
    let p ← RegExpExecFallback.parse ts
    guard (RegExpExecFallback.check p)
    return kind
  | ["regExpExecIdentity"] => do
    guard (headerOK header)
    let .ok ts := RegExpExecIdentity.lexAll body | none
    let p ← RegExpExecIdentity.parse ts
    guard (RegExpExecIdentity.check p)
    return kind
  | ["regExpFrozen"] => do
    guard (headerOK header)
    let .ok ts := RegExpFrozen.lexAll body | none
    let p ← RegExpFrozen.parse ts
    guard (RegExpFrozen.check p)
    return kind
  | ["regExpIndexCounter"] => do
    guard (headerOK header)
    let .ok ts := RegExpIndexCounter.lexAll body | none
    let p ← RegExpIndexCounter.parse ts
    guard (RegExpIndexCounter.check p)
    return kind
  | ["regExpCompileCommit"] => do
    guard (headerOK header)
    let .ok ts := RegExpCompileCommit.lexAll body | none
    let p ← RegExpCompileCommit.parse ts
    guard (RegExpCompileCommit.check p)
    return kind
  | ["regExpLiveCursor"] => do
    guard (headerOK header)
    let .ok ts := RegExpLiveCursor.lexAll body | none
    let p ← RegExpLiveCursor.parse ts
    guard (RegExpLiveCursor.check p)
    return kind
  | ["regExpFlagHook"] => do
    guard (headerOK header)
    let .ok ts := RegExpFlagHook.lexAll body | none
    let p ← RegExpFlagHook.parse ts
    guard (RegExpFlagHook.check p)
    return kind
  | ["regExpStickyChain"] => do
    guard (headerOK header)
    let .ok ts := RegExpStickyChain.lexAll body | none
    let p ← RegExpStickyChain.parse ts
    guard (RegExpStickyChain.check p)
    return kind
  | ["regExpExecMatrix"] => do
    guard (headerOK header)
    let .ok ts := RegExpExecMatrix.lexAll body | none
    let p ← RegExpExecMatrix.parse ts
    guard (RegExpExecMatrix.check p)
    return kind
  | ["regExpReplaceCompile"] => do
    guard (headerOK header)
    let .ok ts := RegExpReplaceCompile.lexAll body | none
    let p ← RegExpReplaceCompile.parse ts
    guard (RegExpReplaceCompile.check p)
    return kind
  | ["regExpReplaceGetter"] => do
    guard (headerOK header)
    let .ok ts := RegExpReplaceGetter.lexAll body | none
    let p ← RegExpReplaceGetter.parse ts
    guard (RegExpReplaceGetter.check p)
    return kind
  | ["regExpFlagSwap"] => do
    guard (headerOK header)
    let .ok ts := RegExpFlagSwap.lexAll body | none
    let p ← RegExpFlagSwap.parse ts
    guard (RegExpFlagSwap.check p)
    return kind
  | ["regExpSplitSwap"] => do
    guard (headerOK header)
    let .ok ts := RegExpSplitSwap.lexAll body | none
    let p ← RegExpSplitSwap.parse ts
    guard (RegExpSplitSwap.check p)
    return kind
  | ["regExpSplitDeleted"] => do
    guard (headerOK header)
    let .ok ts := RegExpSplitDeleted.lexAll body | none
    let p ← RegExpSplitDeleted.parse ts
    guard (RegExpSplitDeleted.check p)
    return kind
  | ["regExpSplitIsRegExp"] => do
    guard (headerOK header)
    let .ok ts := RegExpSplitIsRegExp.lexAll body | none
    let p ← RegExpSplitIsRegExp.parse ts
    guard (RegExpSplitIsRegExp.check p)
    return kind
  | ["regExpSplitBorrowed"] => do
    guard (headerOK header)
    let .ok ts := RegExpSplitBorrowed.lexAll body | none
    let p ← RegExpSplitBorrowed.parse ts
    guard (RegExpSplitBorrowed.check p)
    return kind
  | ["regExpSplitOvershoot"] => do
    guard (headerOK header)
    let .ok ts := RegExpSplitOvershoot.lexAll body | none
    let p ← RegExpSplitOvershoot.parse ts
    guard (RegExpSplitOvershoot.check p)
    return kind
  | ["regExpSplitInherited"] => do
    guard (headerOK header)
    let .ok ts := RegExpSplitInherited.lexAll body | none
    let p ← RegExpSplitInherited.parse ts
    guard (RegExpSplitInherited.check p)
    return kind
  | ["regExpTestCursor"] => do
    guard (headerOK header)
    let .ok ts := RegExpTestCursor.lexAll body | none
    let p ← RegExpTestCursor.parse ts
    guard (RegExpTestCursor.check p)
    return kind
  | ["regExpTestTrailing"] => do
    guard (headerOK header)
    let .ok ts := RegExpTestTrailing.lexAll body | none
    let p ← RegExpTestTrailing.parse ts
    guard (RegExpTestTrailing.check p)
    return kind
  | ["regExpInventory"] => do
    guard (headerOK header)
    let .ok ts := RegExpInventory.lexAll body | none
    let p ← RegExpInventory.parse ts
    guard (RegExpInventory.check p)
    return kind
  | ["regExpFlagViews"] => do
    guard (headerOK header)
    let .ok ts := RegExpFlagViews.lexAll body | none
    let p ← RegExpFlagViews.parse ts
    guard (RegExpFlagViews.check p)
    return kind
  | ["regExpFlagEntries"] => do
    guard (headerOK header)
    let .ok ts := RegExpFlagEntries.lexAll body | none
    let p ← RegExpFlagEntries.parse ts
    guard (RegExpFlagEntries.check p)
    return kind
  | ["regExpFlagArgument"] => do
    guard (headerOK header)
    let .ok ts := RegExpFlagArgument.lexAll body | none
    let p ← RegExpFlagArgument.parse ts
    guard (RegExpFlagArgument.check p)
    return kind
  | ["regExpReparse"] => do
    guard (headerOK header)
    let .ok ts := RegExpReparse.lexAll body | none
    let p ← RegExpReparse.parse ts
    guard (RegExpReparse.check p)
    return kind
  | ["regExpArity"] => do
    guard (headerOK header)
    let .ok ts := RegExpArity.lexAll body | none
    let p ← RegExpArity.parse ts
    guard (RegExpArity.check p)
    return kind
  | ["regExpVarTest"] => do
    guard (headerOK header)
    let .ok ts := RegExpVarTest.lexAll body | none
    let p ← RegExpVarTest.parse ts
    guard (RegExpVarTest.check p)
    return kind
  | ["regExpClassCapture"] => do
    guard (headerOK header)
    let .ok ts := RegExpClassCapture.lexAll body | none
    let p ← RegExpClassCapture.parse ts
    guard (RegExpClassCapture.check p)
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
