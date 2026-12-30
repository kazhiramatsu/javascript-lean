import Test262RegExpReceiver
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
import Test262RegExpSpaceProbe
import Test262RegExpStickyTable
import Test262RegExpSymbolCall
import Test262RegExpSymbolSplit
import Test262RegExpCursorStore
import Test262RegExpCartesian
import Test262RegExpLineTable
import Test262RegExpSearchTrace
import Test262RegExpMatchEvents
import Test262RegExpArrayWatcher
import Test262RegExpGroupArgument
import Test262RegExpDollarSuffix
import Test262RegExpNewTarget
import Test262RegExpRangeEval
import Test262RegExpRawUnits
import Test262RegExpUnitEscape
import Test262RegExpPointReference
import Test262RegExpUGrammar
import Test262MethodTraitProbe
import Test262RegExpLocked
import Test262RegExpForeignStatic
import Test262RegExpExecColumns
import Test262RegExpShadowDescriptor
import Test262RegExpBufferQuantifier
import Test262RegExpEvalInvalid
import Test262RegExpEvalMath
import Test262StringReplaceStatics
import Test262RegExpForcedIndex
import Test262RegExpPastEnd
import Test262RegExpPrototypeForeign
import Test262RegExpPrototypeSurface
import Test262RegExpInstanceStorage
import Test262RegExpNegativeIndex
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["regExpReceiver"] => do
    guard (headerOK header)
    let .ok ts := RegExpReceiver.lexAll body | none
    let p ← RegExpReceiver.parse ts
    guard (RegExpReceiver.check p)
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
  | ["regExpSpaceProbe"] => do
    guard (headerOK header)
    let .ok ts := RegExpSpaceProbe.lexAll body | none
    let p ← RegExpSpaceProbe.parse ts
    guard (RegExpSpaceProbe.check p)
    return kind
  | ["regExpStickyTable"] => do
    guard (headerOK header)
    let .ok ts := RegExpStickyTable.lexAll body | none
    let p ← RegExpStickyTable.parse ts
    guard (RegExpStickyTable.check p)
    return kind
  | ["regExpSymbolCall"] => do
    guard (headerOK header)
    let .ok ts := RegExpSymbolCall.lexAll body | none
    let p ← RegExpSymbolCall.parse ts
    guard (RegExpSymbolCall.check p)
    return kind
  | ["regExpSymbolSplit"] => do
    guard (headerOK header)
    let .ok ts := RegExpSymbolSplit.lexAll body | none
    let p ← RegExpSymbolSplit.parse ts
    guard (RegExpSymbolSplit.check p)
    return kind
  | ["regExpCursorStore"] => do
    guard (headerOK header)
    let .ok ts := RegExpCursorStore.lexAll body | none
    let p ← RegExpCursorStore.parse ts
    guard (RegExpCursorStore.check p)
    return kind
  | ["regExpCartesian"] => do
    guard (headerOK header)
    let .ok ts := RegExpCartesian.lexAll body | none
    let p ← RegExpCartesian.parse ts
    guard (RegExpCartesian.check p)
    return kind
  | ["regExpLineTable"] => do
    guard (headerOK header)
    let .ok ts := RegExpLineTable.lexAll body | none
    let p ← RegExpLineTable.parse ts
    guard (RegExpLineTable.check p)
    return kind
  | ["regExpSearchTrace"] => do
    guard (headerOK header)
    let .ok ts := RegExpSearchTrace.lexAll body | none
    let p ← RegExpSearchTrace.parse ts
    guard (RegExpSearchTrace.check p)
    return kind
  | ["regExpMatchEvents"] => do
    guard (headerOK header)
    let .ok ts := RegExpMatchEvents.lexAll body | none
    let p ← RegExpMatchEvents.parse ts
    guard (RegExpMatchEvents.check p)
    return kind
  | ["regExpArrayWatcher"] => do
    guard (headerOK header)
    let .ok ts := RegExpArrayWatcher.lexAll body | none
    let p ← RegExpArrayWatcher.parse ts
    guard (RegExpArrayWatcher.check p)
    return kind
  | ["regExpGroupArgument"] => do
    guard (headerOK header)
    let .ok ts := RegExpGroupArgument.lexAll body | none
    let p ← RegExpGroupArgument.parse ts
    guard (RegExpGroupArgument.check p)
    return kind
  | ["regExpDollarSuffix"] => do
    guard (headerOK header)
    let .ok ts := RegExpDollarSuffix.lexAll body | none
    let p ← RegExpDollarSuffix.parse ts
    guard (RegExpDollarSuffix.check p)
    return kind
  | ["regExpNewTarget"] => do
    guard (headerOK header)
    let .ok ts := RegExpNewTarget.lexAll body | none
    let p ← RegExpNewTarget.parse ts
    guard (RegExpNewTarget.check p)
    return kind
  | ["regExpRangeEval"] => do
    guard (headerOK header)
    let .ok ts := RegExpRangeEval.lexAll body | none
    let p ← RegExpRangeEval.parse ts
    guard (RegExpRangeEval.check p)
    return kind
  | ["regExpRawUnits"] => do
    guard (headerOK header)
    let .ok ts := RegExpRawUnits.lexAll body | none
    let p ← RegExpRawUnits.parse ts
    guard (RegExpRawUnits.check p)
    return kind
  | ["regExpUnitEscape"] => do
    guard (headerOK header)
    let .ok ts := RegExpUnitEscape.lexAll body | none
    let p ← RegExpUnitEscape.parse ts
    guard (RegExpUnitEscape.check p)
    return kind
  | ["regExpPointReference"] => do
    guard (headerOK header)
    let .ok ts := RegExpPointReference.lexAll body | none
    let p ← RegExpPointReference.parse ts
    guard (RegExpPointReference.check p)
    return kind
  | ["regExpUGrammar"] => do
    guard (headerOK header)
    let .ok ts := RegExpUGrammar.lexAll body | none
    let p ← RegExpUGrammar.parse ts
    guard (RegExpUGrammar.check p)
    return kind
  | ["methodTraitProbe"] => do
    guard (headerOK header)
    let .ok ts := MethodTraitProbe.lexAll body | none
    let p ← MethodTraitProbe.parse ts
    guard (MethodTraitProbe.check p)
    return kind
  | ["regExpLocked"] => do
    guard (headerOK header)
    let .ok ts := RegExpLocked.lexAll body | none
    let p ← RegExpLocked.parse ts
    guard (RegExpLocked.check p)
    return kind
  | ["regExpForeignStatic"] => do
    guard (headerOK header)
    let .ok ts := RegExpForeignStatic.lexAll body | none
    let p ← RegExpForeignStatic.parse ts
    guard (RegExpForeignStatic.check p)
    return kind
  | ["regExpExecColumns"] => do
    guard (headerOK header)
    let .ok ts := RegExpExecColumns.lexAll body | none
    let p ← RegExpExecColumns.parse ts
    guard (RegExpExecColumns.check p)
    return kind
  | ["regExpShadowDescriptor"] => do
    guard (headerOK header)
    let .ok ts := RegExpShadowDescriptor.lexAll body | none
    let p ← RegExpShadowDescriptor.parse ts
    guard (RegExpShadowDescriptor.check p)
    return kind
  | ["regExpBufferQuantifier"] => do
    guard (headerOK header)
    let .ok ts := RegExpBufferQuantifier.lexAll body | none
    let p ← RegExpBufferQuantifier.parse ts
    guard (RegExpBufferQuantifier.check p)
    return kind
  | ["regExpEvalInvalid"] => do
    guard (headerOK header)
    let .ok ts := RegExpEvalInvalid.lexAll body | none
    let p ← RegExpEvalInvalid.parse ts
    guard (RegExpEvalInvalid.check p)
    return kind
  | ["regExpEvalMath"] => do
    guard (headerOK header)
    let .ok ts := RegExpEvalMath.lexAll body | none
    let p ← RegExpEvalMath.parse ts
    guard (RegExpEvalMath.check p)
    return kind
  | ["stringReplaceStatics"] => do
    guard (headerOK header)
    let .ok ts := StringReplaceStatics.lexAll body | none
    let p ← StringReplaceStatics.parse ts
    guard (StringReplaceStatics.check p)
    return kind
  | ["regExpForcedIndex"] => do
    guard (headerOK header)
    let .ok ts := RegExpForcedIndex.lexAll body | none
    let p ← RegExpForcedIndex.parse ts
    guard (RegExpForcedIndex.check p)
    return kind
  | ["regExpPastEnd"] => do
    guard (headerOK header)
    let .ok ts := RegExpPastEnd.lexAll body | none
    let p ← RegExpPastEnd.parse ts
    guard (RegExpPastEnd.check p)
    return kind
  | ["regExpPrototypeForeign"] => do
    guard (headerOK header)
    let .ok ts := RegExpPrototypeForeign.lexAll body | none
    let p ← RegExpPrototypeForeign.parse ts
    guard (RegExpPrototypeForeign.check p)
    return kind
  | ["regExpPrototypeSurface"] => do
    guard (headerOK header)
    let .ok ts := RegExpPrototypeSurface.lexAll body | none
    let p ← RegExpPrototypeSurface.parse ts
    guard (RegExpPrototypeSurface.check p)
    return kind
  | ["regExpInstanceStorage"] => do
    guard (headerOK header)
    let chunks ← RegExpInstanceStorage.chunks body
    guard (RegExpInstanceStorage.check (chunks.toList.map Prod.snd))
    return kind
  | ["regExpNegativeIndex"] => do
    guard (headerOK header)
    let .ok ts := RegExpNegativeIndex.lexAll body | none
    let p ← RegExpNegativeIndex.parse ts
    guard (RegExpNegativeIndex.check p)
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
