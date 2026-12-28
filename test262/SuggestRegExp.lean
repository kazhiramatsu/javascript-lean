import Test262RegExpWordFallback
import Test262RegExpWordIterator
import Test262RegExpMatchReject
import Test262RegExpMatchError
import Test262RegExpMatchPoison
import Test262RegExpMatchIterator
import Test262RegExpMatchSnapshot
import Test262RegExpMatchOrder
import Test262RegExpCursor
import Test262RegExpCount
import Test262RegExpArray
import Test262RegExpCompare
import Test262RegExpBorrow
import Test262RegExpCollect
import Test262RegExpOffset
import Test262RegExpArrayTail
import Test262RegExpThrow
import Test262RegExpQuery
import Test262RegExpCustom
import Test262RegExpMatches
import Test262RegExpNamed
import Test262RegExpItems
import Test262RegExpAttributes
import Test262RegExpZero
import Test262RegExpInvocation
import Test262RegExpGlobal
import Test262RegExpFlagError
import Test262RegExpSubstitution
import Test262RegExpGlobalPrint
import Test262RegExpReplaceState
import Test262RegExpResult
import Test262RegExpSeries
import Test262RegExpCallback
import Test262RegExpArguments
import Test262RegExpThis
import Test262RegExpGroups
import Test262RegExpHint
import Test262RegExpParts
import Test262RegExpSplitEarly
import Test262RegExpSplitSpecies
import Test262RegExpSplitCapture
import Test262RegExpSplitDynamic
import Test262RegExpSplitClamp
import Test262RegExpSplitForeign
import Test262RegExpUnicodeSplit
import Test262RegExpUnicodeMatch
import Test262RegExpUnicodeExec
import Test262RegExpUnicodeFlag
import Test262RegExpLiteral
import Test262RegExpContext
import Test262RegExpInvalid
import Test262RegExpModifier
import Test262RegExpModeError
import Test262RegExpCopy
import Test262RegExpSource
import Test262RegExpIdentity
import Test262RegExpCoercion
import Test262RegExpBuilt
import Test262RegExpKind
import Test262RegExpModifierParts
import Test262RegExpGuard
import Test262RegExpEscape
import Test262RegExpEscapeParts
import Test262RegExpEscapeType
import Test262RegExpEscapeLoop
import Test262RegExpUnicodeError
import Test262RegExpUnicodeLoop
import Test262RegExpFold
import Test262RegExpDelimiter
import Test262RegExpPoint
import Test262RegExpDot
import Test262RegExpControl
import Test262RegExpColumns
import Test262RegExpRelation
import Test262RegExpAccessor
import Test262RegExpHierarchy
import Test262RegExpProperties
import Test262RegExpFlagRows
import Test262RegExpOverride
import Test262RegExpIndexView
import Test262RegExpTemplate
import Test262RegExpAlternative
import Test262RegExpArrow
import Test262RegExpShadow
import Test262RegExpTrack
import Test262RegExpGroupView
import Test262RegExpNameReplace
import Test262RegExpShield
import Test262RegExpSweep
import Test262RegExpPunctuation
import Test262RegExpNest
import Test262RegExpSpace
import Test262RegExpSpaceLoop
import Test262RegExpSetFold
import Test262RegExpSetAlias
import Test262RegExpLexicalMatch
import Test262RegExpWide
import Test262RegExpBehind
import Test262RegExpOutput
import Test262RegExpPatternReplace
import Test262RegExpSequence
import Test262RegExpPassage
import Test262RegExpDetached
import Test262RegExpQuote
import Test262RegExpQuoteUnicode
import Test262RegExpFunction
import Test262RegExpLine
import Test262RegExpBirth
import Test262RegExpLastIndex
import Test262RegExpFactory
import Test262RegExpCodePoint
import Test262RegExpCell
import Test262RegExpLink
import Test262RegExpNameEval
import Test262RegExpText
import Test262RegExpCompileTraits
import Test262RegExpRecompile
import Test262RegExpCompileAlias
import Test262RegExpCompileGuard
import Test262RegExpCompileCoercion
import Test262RegExpCompileProperties
import Test262RegExpCompileFlags
import Test262RegExpCompileSplit
import Test262RegExpLegacyMatch
import Test262RegExpLegacyParts
import Test262RegExpLegacyArray
import Test262RegExpLegacyReuse
import Test262RegExpLegacyBehind
import Test262RegExpLegacyNames
import Test262RegExpGrid
import Test262RegExpStatement
import Test262RegExpStatementEval
import Test262RegExpTextSearch
import Test262RegExpTextMatch
import Test262RegExpTextReplace
import Test262RegExpTextCollect
import Test262RegExpInvalidControl
import Test262RegExpNewMatcher
import Test262RegExpTextSeparator
import Test262RegExpNumberSplit
import Test262RegExpSeparatorObject
import Test262RegExpSubclassReplace
import Test262RegExpSubclassCallback
import Lean.Data.Json

/- Closed discovery routes that do not fall back to the general selector.
The JavaScript driver partitions input and restores original source order.
No candidate decision is accepted as evidence by the kernel replay. -/
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["regExpQuery"] => do
    guard (headerOK header)
    if let .ok ts := RegExpUnicodeMatch.lexAll body then
      if let some p := RegExpUnicodeMatch.parse ts then
        if RegExpUnicodeMatch.check p then return "regExpUnicodeMatch"
    if let .ok ts := RegExpCustom.lexAll body then
      if let some p := RegExpCustom.parse ts then
        if RegExpCustom.check p then return "regExpCustom"
    let .ok ts := RegExpQuery.lexAll body | none
    let p ← RegExpQuery.parse ts
    guard (RegExpQuery.check p)
    return kind
  | ["regExpMatches"] => do
    guard (headerOK header)
    if let .ok ts := RegExpUnicodeFlag.lexAll body then
      if let some p := RegExpUnicodeFlag.parse ts then
        if RegExpUnicodeFlag.check p then return "regExpUnicodeFlag"
    if let .ok ts := RegExpUnicodeMatch.lexAll body then
      if let some p := RegExpUnicodeMatch.parse ts then
        if RegExpUnicodeMatch.check p then return "regExpUnicodeMatch"
    if let .ok ts := RegExpNamed.lexAll body then
      if let some p := RegExpNamed.parse ts then
        if RegExpNamed.check p then return "regExpNamed"
    if let .ok ts := RegExpItems.lexAll body then
      if let some p := RegExpItems.parse ts then
        if RegExpItems.check p then return "regExpItems"
    if let .ok ts := RegExpAttributes.lexAll body then
      if let some p := RegExpAttributes.parse ts then
        if RegExpAttributes.check p then return "regExpAttributes"
    if let .ok ts := RegExpZero.lexAll body then
      if let some p := RegExpZero.parse ts then
        if RegExpZero.check p then return "regExpZero"
    if let .ok ts := RegExpInvocation.lexAll body then
      if let some p := RegExpInvocation.parse ts then
        if RegExpInvocation.check p then return "regExpInvocation"
    if let .ok ts := RegExpGlobal.lexAll body then
      if let some p := RegExpGlobal.parse ts then
        if RegExpGlobal.check p then return "regExpGlobal"
    if let .ok ts := RegExpFlagError.lexAll body then
      if let some p := RegExpFlagError.parse ts then
        if RegExpFlagError.check p then return "regExpFlagError"
    let .ok ts := RegExpMatches.lexAll body | none
    let p ← RegExpMatches.parse ts
    guard (RegExpMatches.check p)
    return kind
  | ["regExpThisStrict"] => do
    guard (headerOK header)
    let .ok ts := RegExpThis.lexAll body | none
    let p ← RegExpThis.parse ts
    guard (RegExpThis.check true p)
    return kind
  | ["regExpThisSloppy"] => do
    guard (headerOK header)
    let .ok ts := RegExpThis.lexAll body | none
    let p ← RegExpThis.parse ts
    guard (RegExpThis.check false p)
    return kind
  | ["regExpInvocation"] => do
    guard (headerOK header)
    if let .ok ts := RegExpShield.lexAll body then
      if let some p := RegExpShield.parse ts then
        if RegExpShield.check p then return "regExpShield"
    if let .ok ts := RegExpNameReplace.lexAll body then
      if let some p := RegExpNameReplace.parse ts then
        if RegExpNameReplace.check p then return "regExpNameReplace"
    if let .ok ts := RegExpUnicodeFlag.lexAll body then
      if let some p := RegExpUnicodeFlag.parse ts then
        if RegExpUnicodeFlag.check p then return "regExpUnicodeFlag"
    if let .ok ts := RegExpUnicodeMatch.lexAll body then
      if let some p := RegExpUnicodeMatch.parse ts then
        if RegExpUnicodeMatch.check p then return "regExpUnicodeMatch"
    if let .ok ts := RegExpFlagError.lexAll body then
      if let some p := RegExpFlagError.parse ts then
        if RegExpFlagError.check p then return "regExpFlagError"
    if let .ok ts := RegExpSubstitution.lexAll body then
      if let some p := RegExpSubstitution.parse ts then
        if RegExpSubstitution.check p then return "regExpSubstitution"
    if let .ok ts := RegExpGlobalPrint.lexAll body then
      if let some p := RegExpGlobalPrint.parse ts then
        if RegExpGlobalPrint.check p then return "regExpGlobalPrint"
    if let .ok ts := RegExpReplaceState.lexAll body then
      if let some p := RegExpReplaceState.parse ts then
        if RegExpReplaceState.check p then return "regExpReplaceState"
    if let .ok ts := RegExpResult.lexAll body then
      if let some p := RegExpResult.parse ts then
        if RegExpResult.check p then return "regExpResult"
    if let .ok ts := RegExpSeries.lexAll body then
      if let some p := RegExpSeries.parse ts then
        if RegExpSeries.check p then return "regExpSeries"
    if let .ok ts := RegExpCallback.lexAll body then
      if let some p := RegExpCallback.parse ts then
        if RegExpCallback.check p then return "regExpCallback"
    if let .ok ts := RegExpArguments.lexAll body then
      if let some p := RegExpArguments.parse ts then
        if RegExpArguments.check p then return "regExpArguments"
    if let .ok ts := RegExpGroups.lexAll body then
      if let some p := RegExpGroups.parse ts then
        if RegExpGroups.check p then return "regExpGroups"
    if let .ok ts := RegExpHint.lexAll body then
      if let some p := RegExpHint.parse ts then
        if RegExpHint.check p then return "regExpHint"
    let .ok ts := RegExpInvocation.lexAll body | none
    let p ← RegExpInvocation.parse ts
    guard (RegExpInvocation.check p)
    return kind
  | ["regExpSplitForeign"] => do
    guard (headerOK header)
    let .ok ts := RegExpSplitForeign.lexAll body | none
    let p ← RegExpSplitForeign.parse ts
    guard (RegExpSplitForeign.check p)
    return kind
  | ["regExpParts"] => do
    guard (headerOK header)
    if let .ok ts := RegExpSplitEarly.lexAll body then
      if let some p := RegExpSplitEarly.parse ts then
        if RegExpSplitEarly.check p then return "regExpSplitEarly"
    if let .ok ts := RegExpSplitSpecies.lexAll body then
      if let some p := RegExpSplitSpecies.parse ts then
        if RegExpSplitSpecies.check p then return "regExpSplitSpecies"
    if let .ok ts := RegExpSplitCapture.lexAll body then
      if let some p := RegExpSplitCapture.parse ts then
        if RegExpSplitCapture.check p then return "regExpSplitCapture"
    if let .ok ts := RegExpSplitDynamic.lexAll body then
      if let some p := RegExpSplitDynamic.parse ts then
        if RegExpSplitDynamic.check p then return "regExpSplitDynamic"
    if let .ok ts := RegExpSplitClamp.lexAll body then
      if let some p := RegExpSplitClamp.parse ts then
        if RegExpSplitClamp.check p then return "regExpSplitClamp"
    if let .ok ts := RegExpUnicodeSplit.lexAll body then
      if let some p := RegExpUnicodeSplit.parse ts then
        if RegExpUnicodeSplit.check p then return "regExpUnicodeSplit"
    let .ok ts := RegExpParts.lexAll body | none
    let p ← RegExpParts.parse ts
    guard (RegExpParts.check p)
    return kind
  | ["regExpEscape"] => do
    guard (headerOK header)
    -- The loop grammar also accepts straight-line inputs. Prefer the
    -- smaller grammar, including its partitioned replay for long inputs.
    if let .ok ts := RegExpEscape.lexAll body then
      if let some p := RegExpEscape.parse ts then
        if RegExpEscape.check p then
          return if body.utf8ByteSize > 4096 then "regExpEscapeParts" else kind
    if let .ok ts := RegExpEscapeLoop.lexAll body then
      if let some p := RegExpEscapeLoop.parse ts then
        if RegExpEscapeLoop.check p then return "regExpEscapeLoop"
    if let .ok ts := RegExpEscapeType.lexAll body then
      if let some p := RegExpEscapeType.parse ts then
        if RegExpEscapeType.check p then return "regExpEscapeType"
    none
  | ["regExpGroupView"] => do
    guard (headerOK header)
    let .ok ts := RegExpGroupView.lexAll body | none
    let p ← RegExpGroupView.parse ts
    guard (RegExpGroupView.check p)
    return kind
  | ["regExpLastIndex"] => do
    guard (headerOK header)
    if let .ok ts := RegExpCompileTraits.lexAll body then
      if let some p := RegExpCompileTraits.parse ts then
        if RegExpCompileTraits.check p then return "regExpCompileTraits"
    let .ok ts := RegExpLastIndex.lexAll body | none
    let p ← RegExpLastIndex.parse ts
    guard (RegExpLastIndex.check p)
    return kind
  | ["regExpTextSearch"] => do
    guard (headerOK header)
    let .ok ts := RegExpTextSearch.lexAll body | none
    let p ← RegExpTextSearch.parse ts
    guard (RegExpTextSearch.check p)
    return kind
  | ["regExpTextMatch"] => do
    guard (headerOK header)
    let .ok ts := RegExpTextMatch.lexAll body | none
    let p ← RegExpTextMatch.parse ts
    guard (RegExpTextMatch.check p)
    return kind
  | ["regExpTextReplace"] => do
    guard (headerOK header)
    let .ok ts := RegExpTextReplace.lexAll body | none
    let p ← RegExpTextReplace.parse ts
    guard (RegExpTextReplace.check p)
    return kind
  | ["regExpTextCollect"] => do
    guard (headerOK header)
    let .ok ts := RegExpTextCollect.lexAll body | none
    let p ← RegExpTextCollect.parse ts
    guard (RegExpTextCollect.check p)
    return kind
  | ["regExpInvalidControl"] => do
    guard (headerOK header)
    let .ok ts := RegExpInvalidControl.lexAll body | none
    let p ← RegExpInvalidControl.parse ts
    guard (RegExpInvalidControl.check p)
    return kind
  | ["regExpNewMatcher"] => do
    guard (headerOK header)
    let .ok ts := RegExpNewMatcher.lexAll body | none
    let p ← RegExpNewMatcher.parse ts
    guard (RegExpNewMatcher.check p)
    return kind
  | ["regExpTextSeparator"] => do
    guard (headerOK header)
    let .ok ts := RegExpTextSeparator.lexAll body | none
    let p ← RegExpTextSeparator.parse ts
    guard (RegExpTextSeparator.check p)
    return kind
  | ["regExpNumberSplit"] => do
    guard (headerOK header)
    let .ok ts := RegExpNumberSplit.lexAll body | none
    let p ← RegExpNumberSplit.parse ts
    guard (RegExpNumberSplit.check p)
    return kind
  | ["regExpSeparatorObject"] => do
    guard (headerOK header)
    let .ok ts := RegExpSeparatorObject.lexAll body | none
    let p ← RegExpSeparatorObject.parse ts
    guard (RegExpSeparatorObject.check p)
    return kind
  | ["regExpSubclassReplace"] => do
    guard (headerOK header)
    let .ok ts := RegExpSubclassReplace.lexAll body | none
    let p ← RegExpSubclassReplace.parse ts
    guard (RegExpSubclassReplace.check p)
    return kind
  | ["regExpSubclassCallback"] => do
    guard (headerOK header)
    let .ok ts := RegExpSubclassCallback.lexAll body | none
    let p ← RegExpSubclassCallback.parse ts
    guard (RegExpSubclassCallback.check p)
    return kind
  | ["regExpCursor"] => do
    guard (headerOK header)
    if let .ok ts := RegExpLegacyReuse.lexAll body then
      if let some p := RegExpLegacyReuse.parse ts then
        if RegExpLegacyReuse.check p then return "regExpLegacyReuse"
    if let .ok ts := RegExpLegacyBehind.lexAll body then
      if let some p := RegExpLegacyBehind.parse ts then
        if RegExpLegacyBehind.check p then return "regExpLegacyBehind"
    if let .ok ts := RegExpLegacyNames.lexAll body then
      if let some p := RegExpLegacyNames.parse ts then
        if RegExpLegacyNames.check p then return "regExpLegacyNames"
    if let .ok ts := RegExpGrid.lexAll body then
      if let some p := RegExpGrid.parse ts then
        if RegExpGrid.check p then return "regExpGrid"
    if let .ok ts := RegExpStatementEval.lexAll body then
      if let some p := RegExpStatementEval.parse ts then
        if RegExpStatementEval.check p then return "regExpStatementEval"
    if let .ok ts := RegExpStatement.lexAll body then
      if let some p := RegExpStatement.parse ts then
        if RegExpStatement.check p then return "regExpStatement"
    if let .ok ts := RegExpLegacyArray.lexAll body then
      if let some p := RegExpLegacyArray.parse ts then
        if RegExpLegacyArray.check p then return "regExpLegacyArray"
    if let .ok ts := RegExpLegacyMatch.lexAll body then
      if let some p := RegExpLegacyMatch.parse ts then
        if RegExpLegacyMatch.check p then
          return if body.utf8ByteSize > 1024 then "regExpLegacyParts" else "regExpLegacyMatch"
    if let .ok ts := RegExpCompileSplit.lexAll body then
      if let some p := RegExpCompileSplit.parse ts then
        if RegExpCompileSplit.check p then return "regExpCompileSplit"
    if let .ok ts := RegExpCompileFlags.lexAll body then
      if let some p := RegExpCompileFlags.parse ts then
        if RegExpCompileFlags.check p then return "regExpCompileFlags"
    if let .ok ts := RegExpCompileProperties.lexAll body then
      if let some p := RegExpCompileProperties.parse ts then
        if RegExpCompileProperties.check p then return "regExpCompileProperties"
    if let .ok ts := RegExpCompileCoercion.lexAll body then
      if let some p := RegExpCompileCoercion.parse ts then
        if RegExpCompileCoercion.check p then return "regExpCompileCoercion"
    if let .ok ts := RegExpCompileGuard.lexAll body then
      if let some p := RegExpCompileGuard.parse ts then
        if RegExpCompileGuard.check p then return "regExpCompileGuard"
    if let .ok ts := RegExpCompileAlias.lexAll body then
      if let some p := RegExpCompileAlias.parse ts then
        if RegExpCompileAlias.check p then return "regExpCompileAlias"
    if let .ok ts := RegExpRecompile.lexAll body then
      if let some p := RegExpRecompile.parse ts then
        if RegExpRecompile.check p then return "regExpRecompile"
    if let .ok ts := RegExpText.lexAll body then
      if let some p := RegExpText.parse ts then
        if RegExpText.check p then return "regExpText"
    if let .ok ts := RegExpNameEval.lexAll body then
      if let some p := RegExpNameEval.parse ts then
        if RegExpNameEval.check p then return "regExpNameEval"
    if let .ok ts := RegExpLink.lexAll body then
      if let some p := RegExpLink.parse ts then
        if RegExpLink.check p then return "regExpLink"
    if let .ok ts := RegExpCell.lexAll body then
      if let some p := RegExpCell.parse ts then
        if RegExpCell.check p then return "regExpCell"
    if let .ok ts := RegExpCodePoint.lexAll body then
      if let some p := RegExpCodePoint.parse ts then
        if RegExpCodePoint.check p then return "regExpCodePoint"
    if let .ok ts := RegExpFactory.lexAll body then
      if let some p := RegExpFactory.parse ts then
        if RegExpFactory.check p then return "regExpFactory"
    if let .ok ts := RegExpBirth.lexAll body then
      if let some p := RegExpBirth.parse ts then
        if RegExpBirth.check p then return "regExpBirth"
    if let .ok ts := RegExpLine.lexAll body then
      if let some p := RegExpLine.parse ts then
        if RegExpLine.check p then return "regExpLine"
    if let .ok ts := RegExpFunction.lexAll body then
      if let some p := RegExpFunction.parse body ts then
        if RegExpFunction.check p then return "regExpFunction"
    if let .ok ts := RegExpQuoteUnicode.lexAll body then
      if let some p := RegExpQuoteUnicode.parse ts then
        if RegExpQuoteUnicode.check p then return "regExpQuoteUnicode"
    if let .ok ts := RegExpQuote.lexAll body then
      if let some p := RegExpQuote.parse ts then
        if RegExpQuote.check p then return "regExpQuote"
    if let .ok ts := RegExpDetached.lexAll body then
      if let some p := RegExpDetached.parse ts then
        if RegExpDetached.check p then return "regExpDetached"
    if let .ok ts := RegExpPassage.lexAll body then
      if let some p := RegExpPassage.parse ts then
        if RegExpPassage.check p then return "regExpPassage"
    if let .ok ts := RegExpSequence.lexAll body then
      if let some p := RegExpSequence.parse ts then
        if RegExpSequence.check p then return "regExpSequence"
    if let .ok ts := RegExpPatternReplace.lexAll body then
      if let some p := RegExpPatternReplace.parse ts then
        if RegExpPatternReplace.check p then return "regExpPatternReplace"
    if let .ok ts := RegExpOutput.lexAll body then
      if let some p := RegExpOutput.parse ts then
        if RegExpOutput.check p then return "regExpOutput"
    if let .ok ts := RegExpBehind.lexAll body then
      if let some p := RegExpBehind.parse ts then
        if RegExpBehind.check p then return "regExpBehind"
    if let .ok ts := RegExpWide.lexAll body then
      if let some p := RegExpWide.parse ts then
        if RegExpWide.check p then return "regExpWide"
    if let .ok ts := RegExpLexicalMatch.lexAll body then
      if let some p := RegExpLexicalMatch.parse ts then
        if RegExpLexicalMatch.check p then return "regExpLexicalMatch"
    if let .ok ts := RegExpSetAlias.lexAll body then
      if let some p := RegExpSetAlias.parse ts then
        if RegExpSetAlias.check p then return "regExpSetAlias"
    if let .ok ts := RegExpSetFold.lexAll body then
      if let some p := RegExpSetFold.parse ts then
        if RegExpSetFold.check p then return "regExpSetFold"
    if let .ok ts := RegExpSpaceLoop.lexAll body then
      if let some p := RegExpSpaceLoop.parse ts then
        if RegExpSpaceLoop.check p then return "regExpSpaceLoop"
    if let .ok ts := RegExpSpace.lexAll body then
      if let some p := RegExpSpace.parse ts then
        if RegExpSpace.check p then return "regExpSpace"
    if let .ok ts := RegExpNest.lexAll body then
      if let some p := RegExpNest.parse ts then
        if RegExpNest.check p then return "regExpNest"
    if let .ok ts := RegExpPunctuation.lexAll body then
      if let some p := RegExpPunctuation.parse ts then
        if RegExpPunctuation.check p then return "regExpPunctuation"
    if let .ok ts := RegExpSweep.lexAll body then
      if let some p := RegExpSweep.parse ts then
        if RegExpSweep.check p then return "regExpSweep"
    if let .ok ts := RegExpTrack.lexAll body then
      if let some p := RegExpTrack.parse ts then
        if RegExpTrack.check p then return "regExpTrack"
    if let .ok ts := RegExpShadow.lexAll body then
      if let some p := RegExpShadow.parse ts then
        if RegExpShadow.check p then return "regExpShadow"
    if let .ok ts := RegExpArrow.lexAll body then
      if let some p := RegExpArrow.parse ts then
        if RegExpArrow.check p then return "regExpArrow"
    if let .ok ts := RegExpAlternative.lexAll body then
      if let some p := RegExpAlternative.parse ts then
        if RegExpAlternative.check p then return "regExpAlternative"
    if let .ok ts := RegExpTemplate.lexAll body then
      if let some p := RegExpTemplate.parse ts then
        if RegExpTemplate.check p then return "regExpTemplate"
    if let .ok ts := RegExpIndexView.lexAll body then
      if let some p := RegExpIndexView.parse ts then
        if RegExpIndexView.check p then return "regExpIndexView"
    if let .ok ts := RegExpOverride.lexAll body then
      if let some p := RegExpOverride.parse ts then
        if RegExpOverride.check p then return "regExpOverride"
    if let .ok ts := RegExpFlagRows.lexAll body then
      if let some p := RegExpFlagRows.parse ts then
        if RegExpFlagRows.check p then return "regExpFlagRows"
    if let .ok ts := RegExpProperties.lexAll body then
      if let some p := RegExpProperties.parse ts then
        if RegExpProperties.check p then return "regExpProperties"
    if let .ok ts := RegExpHierarchy.lexAll body then
      if let some p := RegExpHierarchy.parse ts then
        if RegExpHierarchy.check p then return "regExpHierarchy"
    if let .ok ts := RegExpAccessor.lexAll body then
      if let some p := RegExpAccessor.parse ts then
        if RegExpAccessor.check p then return "regExpAccessor"
    if let .ok ts := RegExpRelation.lexAll body then
      if let some p := RegExpRelation.parse ts then
        if RegExpRelation.check p then return "regExpRelation"
    if let .ok ts := RegExpColumns.lexAll body then
      if let some p := RegExpColumns.parse ts then
        if RegExpColumns.check p then return "regExpColumns"
    if let .ok ts := RegExpControl.lexAll body then
      if let some p := RegExpControl.parse ts then
        if RegExpControl.check p then return "regExpControl"
    if let .ok ts := RegExpDot.lexAll body then
      if let some p := RegExpDot.parse ts then
        if RegExpDot.check p then return "regExpDot"
    if let .ok ts := RegExpPoint.lexAll body then
      if let some p := RegExpPoint.parse ts then
        if RegExpPoint.check p then return "regExpPoint"
    if let .ok ts := RegExpUnicodeLoop.lexAll body then
      if let some p := RegExpUnicodeLoop.parse ts then
        if RegExpUnicodeLoop.check p then return "regExpUnicodeLoop"
    if let .ok ts := RegExpUnicodeError.lexAll body then
      if let some p := RegExpUnicodeError.parse ts then
        if RegExpUnicodeError.check p then return "regExpUnicodeError"
    if let .ok ts := RegExpGuard.lexAll body then
      if let some p := RegExpGuard.parse ts then
        if RegExpGuard.check p then return "regExpGuard"
    if let .ok ts := RegExpKind.lexAll body then
      if let some p := RegExpKind.parse ts then
        if RegExpKind.check p then return "regExpKind"
    if let .ok ts := RegExpBuilt.lexAll body then
      if let some p := RegExpBuilt.parse ts then
        if RegExpBuilt.check p then return "regExpBuilt"
    -- Prefer the literal-only grammar over the general conversion grammar.
    if let .ok ts := RegExpInvalid.lexAll body then
      if let some p := RegExpInvalid.parse ts then
        if RegExpInvalid.check p then return "regExpInvalid"
    if let .ok ts := RegExpCoercion.lexAll body then
      if let some p := RegExpCoercion.parse ts then
        if RegExpCoercion.check p then return "regExpCoercion"
    if let .ok ts := RegExpUnicodeExec.lexAll body then
      if let some p := RegExpUnicodeExec.parse ts then
        if RegExpUnicodeExec.check p then return "regExpUnicodeExec"
    if let .ok ts := RegExpCount.lexAll body then
      if let some p := RegExpCount.parse ts then
        if RegExpCount.check p then return "regExpCount"
    if let .ok ts := RegExpArray.lexAll body then
      if let some p := RegExpArray.parse ts then
        if RegExpArray.check p then return "regExpArray"
    if let .ok ts := RegExpCompare.lexAll body then
      if let some p := RegExpCompare.parse ts then
        if RegExpCompare.check p then return "regExpCompare"
    if let .ok ts := RegExpBorrow.lexAll body then
      if let some p := RegExpBorrow.parse ts then
        if RegExpBorrow.check p then return "regExpBorrow"
    if let .ok ts := RegExpCollect.lexAll body then
      if let some p := RegExpCollect.parse ts then
        if RegExpCollect.check p then return "regExpCollect"
    if let .ok ts := RegExpOffset.lexAll body then
      if let some p := RegExpOffset.parse ts then
        if RegExpOffset.check p then return "regExpOffset"
    if let .ok ts := RegExpArrayTail.lexAll body then
      if let some p := RegExpArrayTail.parse ts then
        if RegExpArrayTail.check p then return "regExpArrayTail"
    if let .ok ts := RegExpThrow.lexAll body then
      if let some p := RegExpThrow.parse ts then
        if RegExpThrow.check p then return "regExpThrow"
    if let .ok ts := RegExpCursor.lexAll body then
      if let some p := RegExpCursor.parse ts then
        if RegExpCursor.check p then return kind
    if let .ok ts := RegExpContext.lexAll body then
      if let some p := RegExpContext.parse ts then
        if RegExpContext.check p then return "regExpContext"
    if let .ok ts := RegExpLiteral.lexAll body then
      if let some p := RegExpLiteral.parse ts then
        if RegExpLiteral.check p then return "regExpLiteral"
    if let .ok ts := RegExpIdentity.lexAll body then
      if let some p := RegExpIdentity.parse ts then
        if RegExpIdentity.check p then return "regExpIdentity"
    if let .ok ts := RegExpSource.lexAll body then
      if let some p := RegExpSource.parse ts then
        if RegExpSource.check p then return "regExpSource"
    if let .ok ts := RegExpCopy.lexAll body then
      if let some p := RegExpCopy.parse ts then
        if RegExpCopy.check p then return "regExpCopy"
    if let .ok ts := RegExpModeError.lexAll body then
      if let some p := RegExpModeError.parse ts then
        if RegExpModeError.check p then return "regExpModeError"
    if let .ok ts := RegExpModifier.lexAll body then
      if let some p := RegExpModifier.parse ts then
        if RegExpModifier.check p then
          return if body.utf8ByteSize > 4096 then "regExpModifierParts" else "regExpModifier"
    if let .ok ts := RegExpFold.lexAll body then
      if let some p := RegExpFold.parse ts then
        if RegExpFold.check p then return "regExpFold"
    if let .ok ts := RegExpDelimiter.lexAll body then
      if let some p := RegExpDelimiter.parse ts then
        if RegExpDelimiter.check p then return "regExpDelimiter"
    none
  | ["regExpMatchIterator"] => do
    guard (headerOK header)
    if let .ok ts := RegExpMatchSnapshot.lexAll body then
      if let some p := RegExpMatchSnapshot.parse ts then
        if RegExpMatchSnapshot.check p then return "regExpMatchSnapshot"
    let .ok ts := RegExpMatchIterator.lexAll body | none
    let p ← RegExpMatchIterator.parse ts
    guard (RegExpMatchIterator.check p)
    return kind
  | ["regExpMatchReject"] => do
    guard (headerOK header)
    if let .ok ts := RegExpMatchError.lexAll body then
      if let some p := RegExpMatchError.parse ts then
        if RegExpMatchError.check p then return "regExpMatchError"
    if let .ok ts := RegExpMatchPoison.lexAll body then
      if let some p := RegExpMatchPoison.parse ts then
        if RegExpMatchPoison.check p then return "regExpMatchPoison"
    if let .ok ts := RegExpMatchOrder.lexAll body then
      if let some p := RegExpMatchOrder.parse ts then
        if RegExpMatchOrder.check p then return "regExpMatchOrder"
    let .ok ts := RegExpMatchReject.lexAll body | none
    let p ← RegExpMatchReject.parse ts
    guard (RegExpMatchReject.check p)
    return kind
  | ["regExpWordIterator"] => do
    guard (headerOK header)
    let .ok ts := RegExpWordIterator.lexAll body | none
    if let some p := RegExpWordFallback.parse ts then
      if RegExpWordFallback.check p then return "regExpWordFallback"
    let program ← RegExpWordIterator.parse ts
    guard (RegExpWordIterator.check program)
    return kind
  | ["regExpWordFallback"] => do
    guard (headerOK header)
    let .ok ts := RegExpWordFallback.lexAll body | none
    let program ← RegExpWordFallback.parse ts
    guard (RegExpWordFallback.check program)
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
