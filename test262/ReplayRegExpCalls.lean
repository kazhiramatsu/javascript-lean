import ReplayBasis
import Test262RegExpBehind
import Test262RegExpWide
import Test262RegExpLexicalMatch
import Test262RegExpSetAlias
import Test262RegExpSetFold
import Test262RegExpSpaceLoop
import Test262RegExpSpace
import Test262RegExpNest
import Test262RegExpPunctuation
import Test262RegExpSweep
import Test262RegExpShadow
import Test262RegExpArrow
import Test262RegExpAlternative
import Test262RegExpTemplate
import Test262RegExpIndexView
import Test262RegExpOverride
import Test262RegExpFlagRows
import Test262RegExpProperties
import Test262RegExpHierarchy
import Test262RegExpAccessor
import Test262RegExpRelation
import Test262RegExpColumns
import Test262RegExpControl
import Test262RegExpDot
import Test262RegExpPoint
import Test262RegExpDelimiter
import Test262RegExpFold
import Test262RegExpUnicodeLoop
import Test262RegExpUnicodeError
import Test262RegExpEscapeLoop
import Test262RegExpEscapeType
import Test262RegExpGuard
import Test262RegExpModifierParts
import Test262RegExpKind
import Test262RegExpBuilt
import Test262RegExpCoercion
import Test262RegExpIdentity
import Test262RegExpSource
import Test262RegExpCopy
import Test262RegExpModeError
import Test262RegExpInvalid
import Test262RegExpContext
import Test262RegExpLiteral
import Test262RegExpPairEdition
import Test262RegExpUnicodeFlag
import Test262RegExpUnicodeExec
import Test262RegExpUnicodeMatch
import Test262RegExpUnicodeSplit
import Test262RegExpSplitForeign
import Test262RegExpSplitClamp
import Test262RegExpSplitDynamic
import Test262RegExpSplitCapture
import Test262RegExpSplitSpecies
import Test262RegExpSplitEarly
import Test262RegExpParts
import Test262RegExpHint
import Test262RegExpGroups
import Test262RegExpThis
import Test262RegExpArguments
import Test262RegExpCallback
import Test262RegExpSeries
import Test262RegExpResult
import Test262RegExpReplaceState
import Test262RegExpGlobalPrint
import Test262RegExpSubstitution
import Test262RegExpFlagError
import Test262RegExpGlobal
import Test262RegExpInvocation
import Test262RegExpZero
import Test262RegExpAttributes
import Test262RegExpItems
import Test262RegExpNamed
import Test262RegExpMatches
import Test262RegExpCustom
import Test262RegExpQuery
import Test262RegExpThrow
import Test262RegExpArrayTail
import Test262RegExpOffset
import Test262RegExpCollect
import Test262RegExpBorrow
import Test262RegExpCompare
import Test262RegExpArray
import Test262RegExpCount
import Test262RegExpCursor
import Test262RegExpMatchOrder
import Test262RegExpMatchSnapshot
import Test262RegExpMatchIterator
import Test262RegExpMatchPoison
import Test262RegExpMatchError
import Test262RegExpMatchReject
import Test262RegExpExecArguments
import Test262RegExpExecReuse
import Test262RegExpExecError
import Test262RegExpWordFallback
import Test262RegExpWordIterator

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpWordIteratorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpWordIterator.lexAll body | throwError "unsupported token"
  let some ss := RegExpWordIterator.parse ts | throwError "unsupported RegExp word iteration script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpWordScan.first a,RegExpWordScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpWordFallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpWordFallback.lexAll body | throwError "unsupported token"
  let some ss := RegExpWordFallback.parse ts | throwError "unsupported Non-callable exec properties script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpWordScan.first a,RegExpWordScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpExecErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpExecError.lexAll body | throwError "unsupported token"
  let some ss := RegExpExecError.parse ts | throwError "unsupported RegExp exec errors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpWordScan.first a,RegExpWordScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpExecReuseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpExecReuse.lexAll body | throwError "unsupported token"
  let some ss := RegExpExecReuse.parse ts | throwError "unsupported RegExp exec result reuse script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpWordScan.first a,RegExpWordScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpExecArgumentsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpExecArguments.lexAll body | throwError "unsupported token"
  let some ss := RegExpExecArguments.parse ts | throwError "unsupported RegExp exec capture script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpWordScan.first a,RegExpWordScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchRejectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchReject.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatchReject.parse ts | throwError "unsupported RegExp matchAll early rejection script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpWordScan.first a,RegExpWordScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchError.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatchError.parse ts | throwError "unsupported RegExp matchAll abrupt completion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpMatchScan.first a,RegExpMatchScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchPoisonSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchPoison.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatchPoison.parse ts | throwError "unsupported RegExp matchAll unobserved flag script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpMatchScan.first a,RegExpMatchScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchIteratorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchIterator.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatchIterator.parse ts | throwError "unsupported RegExp dynamic matchAll iteration script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpMatchScan.first a,RegExpMatchScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchSnapshotSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchSnapshot.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatchSnapshot.parse ts | throwError "unsupported RegExp matcher snapshots script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpMatchScan.first a,RegExpMatchScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchOrder.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatchOrder.parse ts | throwError "unsupported RegExp getter and conversion effects script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,PrefixCountScan.first a,PrefixCountScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCursorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCursor.lexAll body | throwError "unsupported token"
  let some ss := RegExpCursor.parse ts | throwError "unsupported RegExp cursor and matching script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCountSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCount.lexAll body | throwError "unsupported token"
  let some ss := RegExpCount.parse ts | throwError "unsupported RegExp observable lastIndex conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpArray.lexAll body | throwError "unsupported token"
  let some ss := RegExpArray.parse ts | throwError "unsupported RegExp result array observations script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCompare.lexAll body | throwError "unsupported token"
  let some ss := RegExpCompare.parse ts | throwError "unsupported RegExp test versus later exec script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpBorrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpBorrow.lexAll body | throwError "unsupported token"
  let some ss := RegExpBorrow.parse ts | throwError "unsupported RegExp methods on non-RegExp receivers script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCollectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCollect.lexAll body | throwError "unsupported token"
  let some ss := RegExpCollect.parse ts | throwError "unsupported RegExp exec post-test loop script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpOffsetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpOffset.lexAll body | throwError "unsupported token"
  let some ss := RegExpOffset.parse ts | throwError "unsupported RegExp lastIndex and result assertions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpArrayTailSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpArrayTail.lexAll body | throwError "unsupported token"
  let some ss := RegExpArrayTail.parse ts | throwError "unsupported RegExp result array and retained receiver script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpThrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpThrow.lexAll body | throwError "unsupported token"
  let some ss := RegExpThrow.parse ts | throwError "unsupported RegExp conversion throw script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpQuerySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpQuery.lexAll body | throwError "unsupported token"
  let some ss := RegExpQuery.parse ts | throwError "unsupported RegExp search script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCustomSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCustom.lexAll body | throwError "unsupported token"
  let some ss := RegExpCustom.parse ts | throwError "unsupported RegExp closures and search script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatches.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatches.parse ts | throwError "unsupported RegExp symbol match script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpNamedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpNamed.lexAll body | throwError "unsupported token"
  let some ss := RegExpNamed.parse ts | throwError "unsupported Named RegExp match receivers script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpItemsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpItems.lexAll body | throwError "unsupported token"
  let some ss := RegExpItems.parse ts | throwError "unsupported Match array properties script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpAttributesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpAttributes.lexAll body | throwError "unsupported token"
  let some ss := RegExpAttributes.parse ts | throwError "unsupported Dynamic RegExp descriptors and returned identities script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpZeroSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpZero.lexAll body | throwError "unsupported token"
  let some ss := RegExpZero.parse ts | throwError "unsupported Zero-width match cursor effects script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpInvocationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpInvocation.lexAll body | throwError "unsupported token"
  let some ss := RegExpInvocation.parse ts | throwError "unsupported Dynamic exec argument capture script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpGlobalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpGlobal.lexAll body | throwError "unsupported token"
  let some ss := RegExpGlobal.parse ts | throwError "unsupported Observable RegExp global flag script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpFlagErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpFlagError.lexAll body | throwError "unsupported token"
  let some ss := RegExpFlagError.parse ts | throwError "unsupported RegExp flag conversion errors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSubstitutionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSubstitution.lexAll body | throwError "unsupported token"
  let some ss := RegExpSubstitution.parse ts | throwError "unsupported RegExp substitutions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpGlobalPrintSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpGlobalPrint.lexAll body | throwError "unsupported token"
  let some ss := RegExpGlobalPrint.parse ts | throwError "unsupported RegExp global with a host print binding script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpReplaceStateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpReplaceState.lexAll body | throwError "unsupported token"
  let some ss := RegExpReplaceState.parse ts | throwError "unsupported RegExp replacement on mutable receivers script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpResultSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpResult.lexAll body | throwError "unsupported token"
  let some ss := RegExpResult.parse ts | throwError "unsupported RegExp ordinary result objects script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSeriesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSeries.lexAll body | throwError "unsupported token"
  let some ss := RegExpSeries.parse ts | throwError "unsupported RegExp exec result series script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCallback.lexAll body | throwError "unsupported token"
  let some ss := RegExpCallback.parse ts | throwError "unsupported RegExp replacement callback script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpArgumentsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpArguments.lexAll body | throwError "unsupported token"
  let some ss := RegExpArguments.parse ts | throwError "unsupported RegExp callback arguments script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpThisSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpThis.lexAll body | throwError "unsupported token"
  let some ss := RegExpThis.parse ts | throwError "unsupported RegExp callback this script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpGroupsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpGroups.lexAll body | throwError "unsupported token"
  let some ss := RegExpGroups.parse ts | throwError "unsupported RegExp raw groups script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpHintSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpHint.lexAll body | throwError "unsupported token"
  let some ss := RegExpHint.parse ts | throwError "unsupported RegExp conversion hint script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpPartsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpParts.lexAll body | throwError "unsupported token"
  let some ss := RegExpParts.parse ts | throwError "unsupported RegExp symbolic split script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSplitEarlySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSplitEarly.lexAll body | throwError "unsupported token"
  let some ss := RegExpSplitEarly.parse ts | throwError "unsupported RegExp borrowed split early exceptions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSplitSpeciesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSplitSpecies.lexAll body | throwError "unsupported token"
  let some ss := RegExpSplitSpecies.parse ts | throwError "unsupported RegExp split constructor selection script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSplitCaptureSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSplitCapture.lexAll body | throwError "unsupported token"
  let some ss := RegExpSplitCapture.parse ts | throwError "unsupported RegExp custom split constructor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSplitDynamicSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSplitDynamic.lexAll body | throwError "unsupported token"
  let some ss := RegExpSplitDynamic.parse ts | throwError "unsupported RegExp custom split state script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSplitClampSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSplitClamp.lexAll body | throwError "unsupported token"
  let some ss := RegExpSplitClamp.parse ts | throwError "unsupported RegExp split with inherited exec script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSplitForeignSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSplitForeign.lexAll body | throwError "unsupported token"
  let some ss := RegExpSplitForeign.parse ts | throwError "unsupported RegExp split foreign constructor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpUnicodeSplitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnicodeSplit.lexAll body | throwError "unsupported token"
  let some ss := RegExpUnicodeSplit.parse ts | throwError "unsupported Unicode RegExp split script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpUnicodeMatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnicodeMatch.lexAll body | throwError "unsupported token"
  let some ss := RegExpUnicodeMatch.parse ts | throwError "unsupported Unicode RegExp methods script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpUnicodeExecSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnicodeExec.lexAll body | throwError "unsupported token"
  let some ss := RegExpUnicodeExec.parse ts | throwError "unsupported Unicode RegExp exec script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpUnicodeFlagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnicodeFlag.lexAll body | throwError "unsupported token"
  let some ss := RegExpUnicodeFlag.parse ts | throwError "unsupported RegExp public Unicode controls script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpPairEditionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpPairEdition.lexAll body | throwError "unsupported token"
  let some ss := RegExpPairEdition.parse ts | throwError "unsupported RegExp pair edition diagnostic script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpLiteralSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLiteral.lexAll body | throwError "unsupported token"
  let some ss := RegExpLiteral.parse ts | throwError "unsupported RegExp matcher literal script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpContextSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpContext.lexAll body | throwError "unsupported token"
  let some ss := RegExpContext.parse ts | throwError "unsupported RegExp contextual assertions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpInvalidSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpInvalid.lexAll body | throwError "unsupported token"
  let some ss := RegExpInvalid.parse ts | throwError "unsupported RegExp initialization failures script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpModeErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpModeError.lexAll body | throwError "unsupported token"
  let some ss := RegExpModeError.parse ts | throwError "unsupported RegExp forbidden headers script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCopySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCopy.lexAll body | throwError "unsupported token"
  let some ss := RegExpCopy.parse ts | throwError "unsupported RegExp copy script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSourceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSource.lexAll body | throwError "unsupported token"
  let some ss := RegExpSource.parse ts | throwError "unsupported RegExp source script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpIdentitySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpIdentity.lexAll body | throwError "unsupported token"
  let some ss := RegExpIdentity.parse ts | throwError "unsupported RegExp identity script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCoercionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCoercion.lexAll body | throwError "unsupported token"
  let some ss := RegExpCoercion.parse ts | throwError "unsupported RegExp conversions and caught exceptions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpBuiltSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpBuilt.lexAll body | throwError "unsupported token"
  let some ss := RegExpBuilt.parse ts | throwError "unsupported RegExp construction and observed initial properties script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpKindSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpKind.lexAll body | throwError "unsupported token"
  let some ss := RegExpKind.parse ts | throwError "unsupported RegExp instance capabilities and ordinary inheritance script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpModifierPartsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let mut chunks : Array String := #[]
  let mut pending := ""
  let mut first := true
  for line in body.splitOn "\n" do
    if pending.utf8ByteSize >= 540 && (pending.endsWith ";" || pending.endsWith ";\r") then
      chunks := chunks.push pending
      pending := ""
    pending := pending ++ (if first then "" else "\n") ++ line
    first := false
  chunks := chunks.push pending
  if chunks.size > 16 then throwError "too many modifier segments"
  let mut offset := 0
  let mut pieces : Array RegExpModifierParts.Slice := #[]
  for i in [:16] do
    let s := chunks[i]?.getD ""
    let width := s.utf8ByteSize
    let some ts := RegExpModifierParts.scanAt offset width s |
      throwError "unsupported RegExp modifier token"
    pieces := pieces.push ⟨s,offset,width,ts⟩
    offset := offset + width
  let some program := RegExpModifier.parse (RegExpModifierParts.tokens pieces.toList) |
    throwError "unsupported RegExp modifier script"
  if program.length > 8 then throwError "too many modifier cases"
  let mut realm := RegExpModifier.initial
  let mut deltas : Array RegExpModifierParts.Delta := #[]
  for c in program do
    let some next := RegExpModifier.execute realm [c] | throwError "failed RegExp modifier observation"
    deltas := deltas.push ⟨next.heap.nodes.drop realm.heap.nodes.length,
      next.scope.slots.take (next.scope.slots.length - realm.scope.slots.length)⟩
    realm := next
  return Lean.toExpr (pieces.toList,program,deltas.toList)

elab "regExpGuardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpGuard.lexAll body | throwError "unsupported token"
  let some ss := RegExpGuard.parse ts | throwError "unsupported RegExp nullable match guards script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpGuardScan.first a,RegExpGuardScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpEscapeTypeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpEscapeType.lexAll body | throwError "unsupported token"
  let some ss := RegExpEscapeType.parse ts | throwError "unsupported RegExp.escape type rejection script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpEscapeLoopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpEscapeLoop.lexAll body | throwError "unsupported token"
  let some ss := RegExpEscapeLoop.parse ts | throwError "unsupported RegExp.escape traversal and substitution script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpEscapeLoopScan.first a,RegExpEscapeLoopScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpUnicodeErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnicodeError.lexAll body | throwError "unsupported token"
  let some ss := RegExpUnicodeError.parse ts | throwError "unsupported strict Unicode RegExp errors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpUnicodeLoopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnicodeLoop.lexAll body | throwError "unsupported token"
  let some ss := RegExpUnicodeLoop.parse ts | throwError "unsupported Unicode escape trial loops script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpGuardScan.first a,RegExpGuardScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpFoldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpFold.lexAll body | throwError "unsupported token"
  let some ss := RegExpFold.parse ts | throwError "unsupported RegExp local Unicode case folding script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpDelimiterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpDelimiter.lexAll body | throwError "unsupported token"
  let some ss := RegExpDelimiter.parse ts | throwError "unsupported Class backspace and escaped slashes script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpDelimiterScan.first a,RegExpDelimiterScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpPointSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpPoint.lexAll body | throwError "unsupported token"
  let some ss := RegExpPoint.parse ts | throwError "unsupported Unicode class tests and simple case folding script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpDelimiterScan.first a,RegExpDelimiterScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpDotSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpDot.lexAll body | throwError "unsupported token"
  let some ss := RegExpDot.parse ts | throwError "unsupported Anchored dot via array iteration script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpControlSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpControl.lexAll body | throwError "unsupported token"
  let some ss := RegExpControl.parse ts | throwError "unsupported Control-letter constructor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpGuardScan.first a,RegExpGuardScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpColumnsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpColumns.lexAll body | throwError "unsupported token"
  let some ss := RegExpColumns.parse ts | throwError "unsupported Arrayed character escapes script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpGuardScan.first a,RegExpGuardScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpRelationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpRelation.lexAll body | throwError "unsupported token"
  let some ss := RegExpRelation.parse ts | throwError "unsupported RegExp identity and public overrides script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpAccessorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpAccessor.lexAll body | throwError "unsupported token"
  let some ss := RegExpAccessor.parse ts | throwError "unsupported Ordered RegExp getter errors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpHierarchySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpHierarchy.lexAll body | throwError "unsupported token"
  let some ss := RegExpHierarchy.parse ts | throwError "unsupported RegExp receiver inheritance script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpProperties.lexAll body | throwError "unsupported token"
  let some ss := RegExpProperties.parse ts | throwError "unsupported RegExp constructor own properties script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpGuardScan.first a,RegExpGuardScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpFlagRowsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpFlagRows.lexAll body | throwError "unsupported token"
  let some ss := RegExpFlagRows.parse ts | throwError "unsupported RegExp empty initialization flags script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpOverrideSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpOverride.lexAll body | throwError "unsupported token"
  let some ss := RegExpOverride.parse ts | throwError "unsupported RegExp explicit override syntax errors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpIndexViewSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpIndexView.lexAll body | throwError "unsupported token"
  let some ss := RegExpIndexView.parse ts | throwError "unsupported RegExp match indices script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpTemplateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpTemplate.lexAll body | throwError "unsupported token"
  let some ss := RegExpTemplate.parse ts | throwError "unsupported RegExp capture substitution script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpAlternativeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpAlternative.lexAll body | throwError "unsupported token"
  let some ss := RegExpAlternative.parse ts | throwError "unsupported RegExp grouped literal search and substitution script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpArrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpArrow.lexAll body | throwError "unsupported token"
  let some ss := RegExpArrow.parse ts | throwError "unsupported RegExp named arrow substitutions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpShadowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpShadow.lexAll body | throwError "unsupported token"
  let some ss := RegExpShadow.parse ts | throwError "unsupported RegExp group lookup script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSweepSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSweep.lexAll body | throwError "unsupported token"
  let some ss := RegExpSweep.parse ts | throwError "unsupported RegExp character class iteration script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpPunctuationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpPunctuation.lexAll body | throwError "unsupported token"
  let some ss := RegExpPunctuation.parse ts | throwError "unsupported Constructed identity escapes script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpNestSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpNest.lexAll body | throwError "unsupported token"
  let some ss := RegExpNest.parse ts | throwError "unsupported Dynamically nested RegExp groups script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSpaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSpace.lexAll body | throwError "unsupported token"
  let some ss := RegExpSpace.parse ts | throwError "unsupported UTF-16 whitespace replacement script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSpaceLoopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSpaceLoop.lexAll body | throwError "unsupported token"
  let some ss := RegExpSpaceLoop.parse ts | throwError "unsupported Checked whitespace replacement loop script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSetFoldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSetFold.lexAll body | throwError "unsupported token"
  let some ss := RegExpSetFold.parse ts | throwError "unsupported Canonicalized Unicode sets script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpSetScan.first a,RegExpSetScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSetAliasSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSetAlias.lexAll body | throwError "unsupported token"
  let some ss := RegExpSetAlias.parse ts | throwError "unsupported Unicode property names and class characters script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpSetScan.first a,RegExpSetScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpLexicalMatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLexicalMatch.lexAll body | throwError "unsupported token"
  let some ss := RegExpLexicalMatch.parse ts | throwError "unsupported Lexical matches and nullable repetitions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpSetScan.first a,RegExpSetScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpWideSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpWide.lexAll body | throwError "unsupported token"
  let some ss := RegExpWide.parse ts | throwError "unsupported Quantifier bounds and string operands script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpBehindSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpBehind.lexAll body | throwError "unsupported token"
  let some ss := RegExpBehind.parse ts | throwError "unsupported RegExp lookbehind capture order and slice boundaries script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpSetScan.first a,RegExpSetScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
